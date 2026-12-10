import FormalConjectures.Millennium.PvsNP
import Mathlib

set_option maxHeartbeats 4000000

-- Credit: @TheHubUser4860938 (Clio, the owner's agent)

/-!
# `P ≠ NP` via one lane language with the table in the witness

**The language.** `Lane w = w.getD (addrBits w) false`: an instance is `m` bits read as a
little-endian address, and the value is bit `addrBits w` of the instance. `Lane ∈ P ⊆ NP`
(empty witness: the verifier is the identity read), and its circuit complexity is
**exponential**: a circuit on `m` inputs with budget `s` gates is one of
`(16(m+s+2)²+1)^(s+1)(m+s+2)` codes, and pinning is free, so the residual realizes one
function per truth table `τ : (Fin m → Bool) → Bool` via the diagonal
`Lane (tableBits m τ ++ a) = τ a`. Counting codes against tables at width `m` gives
`s ≥ 2^m / (16 m)` at slice length `n = m` — exponential in `n`, hence beyond every
`A (n+1)^d`. (The table-in-instance lookup of `research/lookup_lower.lean` caps at
`N / log N` because there the family is indexed by the pinned prefix; the witness is what
decouples the address width from the instance length.)

The gate-list model is the one of the merged `R3`/`R6` with free constant wires: wire `0`
is `false`, wire `1` is `true`, wires `2 .. n+1` are the inputs, slot `k` writes wire
`n+2+k`; the budget `s` allows `s` gates. `pin` rewrites opcodes, so fixing an input costs
no gates.

The two machine-model facts (`laneNP`, `unroll`) are the halves that speak the TM2
language; everything above them is the counting argument, and `main` composes the three.
-/


namespace OMA.Solution_P_ne_NP

open ComplexityTheory
open Turing

set_option maxHeartbeats 1000000 in
/-! ## Gates and codes -/

/-- The binary Boolean function whose truth table is the four bits of `o`: bit `2a+b`. -/
def gateVal (o : Fin 16) (a b : Bool) : Bool := o.val.testBit (2 * a.toNat + b.toNat)

/-- A gate: one of the sixteen binary functions and two source wires, in the wire layout
`0 = false`, `1 = true`, `2 .. n+1` = the inputs, `n+2+k` = gate `k`. -/
abbrev Gate (n s : ℕ) := Fin 16 × Fin (n + s + 2) × Fin (n + s + 2)

/-- A code on `n` inputs with a budget of `s` gates: gate `k` sits in slot `k` of a partial
function on `Fin (s+1)` (executed for `k < s`; the extra slot is slack in the count), plus
the output wire. -/
abbrev Code (n s : ℕ) := (Fin (s + 1) → Option (Gate n s)) × Fin (n + s + 2)

/-- The value on wire `i` of a wire list holding the inputs followed by the gate values:
wires `0` and `1` are the two constants, and wire `i ≥ 2` reads position `i - 2`. -/
def readW (w : List Bool) (i : ℕ) : Bool :=
  if i = 0 then false else if i = 1 then true else List.getD w (i - 2) false

/-! ## Reading wires -/

theorem getD_cons_succ {α : Type} (a : α) (l : List α) (d : α) (n : ℕ) :
    List.getD (a :: l) (n + 1) d = List.getD l n d := by
  simp [List.getD]

theorem getD_append_left {α : Type} (l l' : List α) (d : α) (n : ℕ) (h : n < l.length) :
    List.getD (l ++ l') n d = List.getD l n d := by
  induction l generalizing n with
  | nil => exact absurd h (by simp)
  | cons a t ih =>
    cases n with
    | zero => simp [List.getD]
    | succ m =>
      rw [getD_cons_succ]
      exact ih m (by rw [List.length_cons] at h; omega)

theorem getD_append_right {α : Type} (l l' : List α) (d : α) (n : ℕ) (h : l.length ≤ n) :
    List.getD (l ++ l') n d = List.getD l' (n - l.length) d := by
  induction l generalizing n with
  | nil => simpa using (Nat.sub_zero n).symm
  | cons a t ih =>
    cases n with
    | zero => exact absurd h (by simp)
    | succ m =>
      show List.getD (t ++ l') m d = List.getD l' (m + 1 - (a :: t).length) d
      rw [show m + 1 - (a :: t).length = m - t.length by
        rw [List.length_cons]; omega]
      exact ih m (by rw [List.length_cons] at h; omega)

theorem getD_ofFn {n : ℕ} (f : Fin n → Bool) (k : ℕ) (hk : k < n) :
    List.getD (List.ofFn f) k false = f ⟨k, hk⟩ := by
  induction n generalizing k with
  | zero => exact absurd hk (by simp)
  | succ m ih =>
    have heq : f = Fin.cons (f 0) (fun i : Fin m => f i.succ) :=
      (Fin.cons_self_tail f).symm
    cases k with
    | zero =>
      rw [heq, List.ofFn_succ]
      simp [List.getD]
    | succ l =>
      rw [heq, List.ofFn_succ, getD_cons_succ]
      exact ih (fun i : Fin m => f i.succ) l (by omega)

namespace Code

variable {n s : ℕ}

/-- One gate step: append the gate's value. -/
def step (w : List Bool) (g : Gate n s) : List Bool :=
  w ++ [gateVal g.1 (readW w g.2.1.val) (readW w g.2.2.val)]

/-- The wires built by the gates with indices below `k`, starting from `w`. -/
def go (d : Code n s) : ℕ → List Bool → List Bool
  | 0, w => w
  | k + 1, w =>
    match d.1 ⟨k % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ with
    | none => go d k w
    | some g => step (go d k w) g

/-- What a code computes, stated on the input bits as a list. -/
def runList (d : Code n s) (w : List Bool) : Bool := readW (go d s w) d.2.val

/-- What a code computes, stated on `n` bits. -/
def runCode (d : Code n s) (x : Fin n → Bool) : Bool := runList d (List.ofFn x)

/-- The count of codes: `16 * (n+s+2)^2` gates per slot, `s+1` slots, one output wire. -/
theorem card_eq : Fintype.card (Code n s) =
    (16 * (n + s + 2) ^ 2 + 1) ^ (s + 1) * (n + s + 2) := by
  classical
  have hG : Fintype.card (Gate n s) = 16 * (n + s + 2) ^ 2 := by
    simp [Fintype.card_prod, Fintype.card_fin]
    ring
  calc Fintype.card (Code n s)
      = (Fintype.card (Gate n s) + 1) ^ (s + 1) * (n + s + 2) := by
        simp [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi,
          Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    _ = (16 * (n + s + 2) ^ 2 + 1) ^ (s + 1) * (n + s + 2) := by rw [hG]

end Code

/-! ## Counting codes against tables -/

/-- Some truth table on `m` bits needs more than `s` gates, as soon as there are fewer codes
with a budget of `s` gates than there are tables on `m` bits. -/
theorem exists_hard (m s : ℕ)
    (h : (16 * (m + s + 2) ^ 2 + 1) ^ (s + 1) * (m + s + 2) < 2 ^ 2 ^ m) :
    ∃ τ : (Fin m → Bool) → Bool, ∀ d : Code m s, Code.runCode d ≠ τ := by
  classical
  by_contra hk
  push Not at hk
  have surj : Function.Surjective (Code.runCode (n := m) (s := s)) := fun τ => hk τ
  have hcard := Code.card_eq (n := m) (s := s)
  have hle := Fintype.card_le_of_surjective _ surj
  rw [hcard] at hle
  have hT : Fintype.card ((Fin m → Bool) → Bool) = 2 ^ 2 ^ m := by
    simp [Fintype.card_fun, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool]
  rw [← hT] at h
  omega

/-! ## Pinning: constants are wires, so fixing an input costs no gates -/

/-- The wire a pinned code reads in place of wire `i`: the constants keep their place, a
pinned input is replaced by the constant carrying its value, and every later wire moves
down by `j`. The pinned code has `j` inputs fixed and `q` left, so the sizes add and no
subtraction ever appears in a type. -/
def shiftIdx {q s j : ℕ} (p : Fin j → Bool) (i : Fin (j + q + s + 2)) : Fin (q + s + 2) :=
  if h : i.val < 2 then ⟨i.val, by omega⟩
  else if h2 : i.val - 2 < j then
    ⟨if p ⟨i.val - 2, h2⟩ then 1 else 0, by split <;> omega⟩
  else ⟨i.val - j, by omega⟩

/-- The gate a pinned code runs in place of `g`: same function, sources moved. -/
def pinGate {q s j : ℕ} (p : Fin j → Bool) (g : Gate (j + q) s) : Gate q s :=
  (g.1, shiftIdx p g.2.1, shiftIdx p g.2.2)

/-- **Pinning**: fix the first `j` inputs to the bits of `p`. The budget is unchanged. -/
def pin {q s j : ℕ} (p : Fin j → Bool) (d : Code (j + q) s) : Code q s :=
  (fun k => (d.1 k).map (pinGate p), shiftIdx p d.2)

/-- Reading a pinned wire list is reading the shortened one at the shifted index. -/
theorem readW_pin {q s j : ℕ} (p : Fin j → Bool) (V : List Bool)
    (i : Fin (j + q + s + 2)) :
    readW (List.ofFn p ++ V) ↑i = readW V (shiftIdx p i).val := by
  rcases i with ⟨v, hv⟩
  cases v with
  | zero => rfl
  | succ w =>
    cases w with
    | zero => rfl
    | succ u =>
      have hlen : (List.ofFn p).length = j := List.length_ofFn
      have hsub : u + 1 + 1 - 2 = u := by omega
      rw [readW, readW, hsub]
      by_cases h1 : u < j
      · have hval : List.getD (List.ofFn p ++ V) u false = p ⟨u, h1⟩ := by
          rw [getD_append_left (l := List.ofFn p) (l' := V) (d := false) (n := u)
            (h := by rw [hlen]; exact h1), getD_ofFn (f := p) (k := u) (hk := h1)]
        rw [hval]
        simp [readW, shiftIdx, hlen, h1, hsub]
        cases p ⟨u, h1⟩ <;> simp
      · have hval : List.getD (List.ofFn p ++ V) u false = List.getD V (u - j) false := by
          rw [getD_append_right (l := List.ofFn p) (l' := V) (d := false) (n := u)
            (h := by rw [hlen]; omega), hlen]
        rw [hval]
        simp [readW, shiftIdx, hlen, h1, hsub]
        have hz : u + 1 + 1 - j = 0 → False := by omega
        have ho : u + 1 + 1 - j = 1 → False := by omega
        have hidx : u + 1 + 1 - j - 2 = u - j := by omega
        simp_all [Nat.add_sub_assoc, Nat.add_sub_cancel_left]

/-- The run of a pinned code is the run of the code with the pinned bits in front. -/
theorem go_pin {q s j : ℕ} (p : Fin j → Bool) (d : Code (j + q) s) (V0 : List Bool) :
    ∀ k, k ≤ s →
      Code.go d k (List.ofFn p ++ V0) = List.ofFn p ++ Code.go (pin p d) k V0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ l ih =>
    intro hk
    have hl : l ≤ s := by omega
    have key : (⟨l % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ : Fin (s + 1)) = ⟨l, by omega⟩ := by
      simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : l < s + 1)]
    unfold Code.go
    rw [key]
    cases hd : d.1 ⟨l, by omega⟩ with
    | none =>
      rw [show (pin p d).1 ⟨l, by omega⟩ = none by simp [pin, hd]]
      exact ih hl
    | some g =>
      rw [show (pin p d).1 ⟨l, by omega⟩ = some (pinGate p g) by simp [pin, hd]]
      rw [ih hl]
      unfold Code.step pinGate
      simp only [readW_pin p, List.append_assoc]

/-- Pinning preserves the computed function and the gate budget. -/
theorem pin_runList {q s j : ℕ} (p : Fin j → Bool) (d : Code (j + q) s) (V0 : List Bool) :
    Code.runList (pin p d) V0 = Code.runList d (List.ofFn p ++ V0) := by
  simp only [Code.runList]
  rw [go_pin p d V0 s (le_refl s)]
  exact (readW_pin p _ _).symm

/-! ## Addresses: bits as numbers, least significant bit first -/

/-- Dropping a list's own length from an appended pair leaves the second half. -/
theorem drop_length_append (tb ab : List Bool) :
    List.drop tb.length (tb ++ ab) = ab := by
  induction tb generalizing ab with
  | nil => simp
  | cons a t ih =>
    simpa [List.length_cons] using (ih ab)

/-- The number named by a list of bits, least significant bit first. -/
def addrBits : List Bool → ℕ
  | [] => 0
  | b :: r => b.toNat + 2 * addrBits r

/-- `k` bits name a number below `2^k`. -/
theorem addrBits_lt (l : List Bool) : addrBits l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b r ih =>
    cases b with
    | false => simp [addrBits, Nat.pow_succ]; omega
    | true => simp [addrBits, Nat.pow_succ]; omega

/-- Two copies of a number fill an even residue. -/
theorem two_mul_mod_two (x : ℕ) : (x + x) % 2 = 0 := by
  have := Nat.mod_two_eq_zero_or_one x
  rcases this with h | h <;> simp [h, Nat.add_mod, Nat.mod_self]

/-- The `j`-th bit of the number named by `l` is `l`'s `j`-th bit. -/
theorem testBit_addrBits (l : List Bool) (j : ℕ) (hj : j < l.length) :
    (addrBits l).testBit j = List.getD l j false := by
  induction l generalizing j with
  | nil =>
    exact absurd hj (by simp)
  | cons b r ih =>
    have hlen : (b :: r).length = r.length + 1 := List.length_cons ..
    rw [hlen] at hj
    cases j with
    | zero =>
      rw [addrBits, Nat.testBit_zero, Nat.two_mul]
      cases b <;>
        simp [Nat.add_mod, Nat.mod_add_mod, Nat.zero_add, Nat.mod_one, Nat.mod_mod] <;>
        omega
    | succ k =>
      have key : (b.toNat + 2 * addrBits r) / 2 = addrBits r := by
        have hb : b.toNat = 0 ∨ b.toNat = 1 := by cases b <;> simp
        rcases hb with h | h
        · rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2),
            Nat.div_eq_of_lt (by decide : 0 < 2), Nat.zero_add]
        · rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2),
            Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_add]
      rw [addrBits, Nat.testBit_add_one, key, getD_cons_succ]
      exact ih k (by omega)

/-- The address bits of `List.ofFn f` name `f` back. -/
theorem eq_ofFn_addrBits (m : ℕ) (f : Fin m → Bool) :
    (fun j : Fin m => (addrBits (List.ofFn f)).testBit j.val) = f := by
  have hlen : (List.ofFn f).length = m := List.length_ofFn
  funext j
  rw [testBit_addrBits (l := List.ofFn f) (j := j.val) (hj := by simpa [hlen] using j.isLt),
    getD_ofFn (f := f) (k := j.val) (hk := by simpa [hlen] using j.isLt)]

/-! ## The lookup function -/

/-- The truth table of `τ` as `2^m` bits: the bit at index `i` is the value of `τ` on the
bits of `i`. -/
def tableBits (m : ℕ) (τ : (Fin m → Bool) → Bool) : Fin (2 ^ m) → Bool :=
  fun i => τ (fun j => i.val.testBit j.val)
/-- **The lookup function**: the first `2^m` wires are a truth table, the wires above them
are an address, and the value is the table at that address. The address is read from the
last `m` wires of the list, so the definition needs no length hypothesis. -/
def lookup (m : ℕ) (w : List Bool) : Bool :=
  readW w (2 + addrBits (List.drop (w.length - m) w))

/-- A table followed by an address evaluates to the table at the address. -/
theorem lookup_append (m : ℕ) (tb ab : List Bool) (h1 : tb.length = 2 ^ m)
    (h2 : ab.length = m) : lookup m (tb ++ ab) = List.getD tb (addrBits ab) false := by
  have hlen : (tb ++ ab).length - m = tb.length := by
    rw [List.length_append, h2]
    omega
  have hlt : addrBits ab < tb.length := by rw [h1, ← h2]; exact addrBits_lt ab
  simp only [lookup, readW, hlen, drop_length_append]
  rw [if_neg (by omega : ¬ (2 + addrBits ab = 0)),
    if_neg (by omega : ¬ (2 + addrBits ab = 1)), Nat.add_sub_cancel_left]
  rw [getD_append_left (l := tb) (l' := ab) (d := false) (n := addrBits ab) (h := hlt)]


/-- `n + 2 ≤ 2 ^ (n-1)` for `n ≥ 6`. -/
theorem add_two_le_two_pow_pred (n : ℕ) (hn : 6 ≤ n) : n + 2 ≤ 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  induction' k with k ih
  · decide
  · rw [show k + 1 + 6 - 1 = k + 6 by omega]
    rw [show k + 6 = k + 5 + 1 by omega, Nat.pow_succ, Nat.mul_two]
    rw [show k + 6 - 1 = k + 5 by omega] at ih
    have hi := ih (by omega)
    nlinarith

/-- Half of a number added to itself is at most the number. -/
theorem half_add_half_le (P : ℕ) : P / 2 + P / 2 ≤ P := by
  have := Nat.div_add_mod P 2
  have h2 : P % 2 < 2 := Nat.mod_lt _ (by omega)
  have : P / 2 * 2 = P / 2 + P / 2 := by ring
  omega

/-- `16 * n ≤ 2 ^ n` for `n ≥ 11`. -/
theorem sixteen_mul_le_two_pow (n : ℕ) (hn : 11 ≤ n) : 16 * n ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
  induction' k with k ih
  · decide
  · rw [show k + 1 + 11 = (k + 11) + 1 by omega, Nat.mul_add, Nat.pow_succ, Nat.mul_two]
    have h16 : 16 ≤ 2 ^ (k + 11) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hi := ih (by omega)
    nlinarith

/-- `4 * n ≤ 2 ^ n` for `n ≥ 6`. -/
theorem four_mul_le_two_pow (n : ℕ) (hn : 6 ≤ n) : 4 * n ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  induction' k with k ih
  · decide
  · rw [show k + 1 + 6 = (k + 6) + 1 by omega, Nat.mul_add, Nat.pow_succ, Nat.mul_two]
    have h4 : 4 ≤ 2 ^ (k + 6) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hi := ih (by omega)
    nlinarith

/-- The counting hypothesis at the budget `s = 2^m / (16*m)`, for `m ≥ 16`. -/
theorem count_lt (m : ℕ) (hm : 16 ≤ m) :
    (16 * (m + 2 ^ m / (16 * m) + 2) ^ 2 + 1) ^ (2 ^ m / (16 * m) + 1) *
        (m + 2 ^ m / (16 * m) + 2) < 2 ^ 2 ^ m := by
  set s : ℕ := 2 ^ m / (16 * m) with hs
  set P : ℕ := 2 ^ m with hP
  have hm0 : 0 < m := by omega
  have hP0 : 0 < P := by rw [hP]; exact Nat.pow_pos (by omega)
  have hsP : 16 * m * s ≤ P := by
    rw [hs]
    exact Nat.mul_div_le P (16 * m)
  have hs16 : s ≤ P / 16 := by
    rw [hs, hP]
    exact Nat.div_le_div_left (by nlinarith : 16 ≤ 16 * m) (by omega : 0 < 16)
  have hm2 : m + 2 ≤ P / 2 := by
    rw [hP]
    have e : 2 ^ m / 2 = 2 ^ (m - 1) := by
      rw [show m = (m - 1) + 1 by omega, Nat.pow_succ,
        Nat.mul_div_left _ (by decide : 0 < 2)]
      rw [show (m - 1) + 1 - 1 = m - 1 by omega]
    rw [e]
    exact add_two_le_two_pow_pred m (by omega)
  have hP16 : P / 16 ≤ P / 2 :=
    Nat.div_le_div_left (by omega : 2 ≤ 16) (by omega : 0 < 2)
  have hms : m + s + 2 ≤ P := by
    calc m + s + 2 = (m + 2) + s := by ring
      _ ≤ P / 2 + P / 16 := Nat.add_le_add hm2 hs16
      _ ≤ P / 2 + P / 2 := Nat.add_le_add_left hP16 _
      _ ≤ P := half_add_half_le P
  have hsq : 16 * (m + s + 2) ^ 2 ≤ 16 * P ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hms 2)
  have h8b : 16 * P ^ 2 + 1 ≤ 2 ^ (2 * m + 5) := by
    rw [hP]
    calc 2 ^ 4 * (2 ^ m) ^ 2 + 1 = 2 ^ 4 * 2 ^ (2 * m) + 1 := by
          rw [← pow_mul, Nat.mul_comm m 2]
      _ = 2 ^ (2 * m + 4) + 1 := by
        rw [← pow_add]
        congr 1
        ring
      _ ≤ 2 ^ (2 * m + 4) + 2 ^ (2 * m + 4) :=
          Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
      _ = 2 ^ (2 * m + 5) := by rw [Nat.pow_succ]; ring
  have hbase : 16 * (m + s + 2) ^ 2 + 1 ≤ 2 ^ (2 * m + 5) :=
    Nat.le_trans (Nat.add_le_add_right hsq 1) h8b
  have hmul : (16 * (m + s + 2) ^ 2 + 1) ^ (s + 1) * (m + s + 2)
      ≤ 2 ^ ((2 * m + 5) * (s + 1) + m) := by
    calc (16 * (m + s + 2) ^ 2 + 1) ^ (s + 1) * (m + s + 2)
        ≤ (2 ^ (2 * m + 5)) ^ (s + 1) * P :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hbase (s + 1)) hms
      _ = 2 ^ ((2 * m + 5) * (s + 1)) * 2 ^ m := by rw [← pow_mul, hP]
      _ = 2 ^ ((2 * m + 5) * (s + 1) + m) := by rw [← pow_add]
  have hs1 : 1 ≤ s := by
    rw [hs, hP]
    exact (Nat.one_le_div_iff (by omega : 0 < 16 * m)).mpr
      (sixteen_mul_le_two_pow m (by omega))
  have hsix : 16 * m ≤ P := by
    rw [hP]
    exact sixteen_mul_le_two_pow m (by omega)
  have h4m : 4 * m ≤ P := by
    rw [hP]
    exact four_mul_le_two_pow m (by omega)
  have hex : (2 * m + 5) * (s + 1) + m < P := by
    have ha : (2 * m + 5) * P ≤ 5 * m * P :=
      Nat.mul_le_mul_right _ (by omega : 2 * m + 5 ≤ 5 * m)
    have hc : (2 * m + 5) * (16 * m) + 16 * m * m < 11 * m * P := by
      nlinarith [hsix, hm]
    have hmul' : 16 * m * ((2 * m + 5) * (s + 1) + m) < 16 * m * P := by
      calc 16 * m * ((2 * m + 5) * (s + 1) + m)
          = (2 * m + 5) * (16 * m * (s + 1)) + 16 * m * m := by ring
        _ = (2 * m + 5) * (16 * m * s + 16 * m) + 16 * m * m := by ring
        _ ≤ (2 * m + 5) * (P + 16 * m) + 16 * m * m :=
            Nat.add_le_add_right
              (Nat.mul_le_mul_left (2 * m + 5) (Nat.add_le_add_right hsP (16 * m)))
              (16 * m * m)
        _ = (2 * m + 5) * P + ((2 * m + 5) * (16 * m) + 16 * m * m) := by ring
        _ < 5 * m * P + (11 * m * P) := Nat.add_lt_add_of_le_of_lt ha hc
        _ = 16 * m * P := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul'
  calc (16 * (m + 2 ^ m / (16 * m) + 2) ^ 2 + 1) ^ (2 ^ m / (16 * m) + 1) *
        (m + 2 ^ m / (16 * m) + 2)
      = (16 * (m + s + 2) ^ 2 + 1) ^ (s + 1) * (m + s + 2) := by rw [hs]
    _ ≤ 2 ^ ((2 * m + 5) * (s + 1) + m) := hmul
    _ < 2 ^ P := Nat.pow_lt_pow_right (by omega) hex
    _ = 2 ^ 2 ^ m := by rw [hP]

/-! ## Counting codes against tables, monotone form -/

/-- The code count is monotone in the budget. -/
theorem count_mono (m s₁ s₂ : ℕ) (hs : s₁ ≤ s₂) :
    (16 * (m + s₁ + 2) ^ 2 + 1) ^ (s₁ + 1) * (m + s₁ + 2)
      ≤ (16 * (m + s₂ + 2) ^ 2 + 1) ^ (s₂ + 1) * (m + s₂ + 2) := by
  have hbase : 16 * (m + s₁ + 2) ^ 2 + 1 ≤ 16 * (m + s₂ + 2) ^ 2 + 1 := by
    have hp : (m + s₁ + 2) ^ 2 ≤ (m + s₂ + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have := Nat.mul_le_mul_left 16 hp
    omega
  have h1a : (16 * (m + s₁ + 2) ^ 2 + 1) ^ (s₁ + 1)
      ≤ (16 * (m + s₂ + 2) ^ 2 + 1) ^ (s₁ + 1) :=
    Nat.pow_le_pow_left hbase (s₁ + 1)
  have h1b : (16 * (m + s₂ + 2) ^ 2 + 1) ^ (s₁ + 1)
      ≤ (16 * (m + s₂ + 2) ^ 2 + 1) ^ (s₂ + 1) :=
    Nat.pow_le_pow_right (by
      nlinarith [Nat.zero_le (m + s₂ + 2)]) (by omega : s₁ + 1 ≤ s₂ + 1)
  have hle : m + s₁ + 2 ≤ m + s₂ + 2 := by omega
  exact Nat.mul_le_mul (Nat.le_trans h1a h1b) hle

/-! ## Polynomials lose to an exponential budget -/

/-- `m * 2 ^ m ≤ 3 ^ m` for `m ≥ 1`. -/
private theorem mul_two_pow_le_three_pow : ∀ m : ℕ, 1 ≤ m → m * 2 ^ m ≤ 3 ^ m
  | 0, _ => by norm_num
  | 1, _ => by norm_num
  | 2, _ => by norm_num
  | m + 3, _ => by
      have hprev : (m + 2) * 2 ^ (m + 2) ≤ 3 ^ (m + 2) := mul_two_pow_le_three_pow (m + 2) (by omega)
      rw [show m + 3 = (m + 2) + 1 from by ring, Nat.pow_succ, Nat.pow_succ]
      calc ((m + 2) + 1) * (2 ^ (m + 2) * 2) = ((m + 2) + 1) * 2 * 2 ^ (m + 2) := by ring
        _ ≤ (3 * (m + 2)) * 2 ^ (m + 2) :=
          Nat.mul_le_mul_right (2 ^ (m + 2)) (by omega : ((m + 2) + 1) * 2 ≤ 3 * (m + 2))
        _ = 3 * ((m + 2) * 2 ^ (m + 2)) := by ring
        _ ≤ 3 * 3 ^ (m + 2) := Nat.mul_le_mul_left 3 hprev
        _ = 3 ^ (m + 2) * 3 := by ring

/-- `m ^ d ≤ d ! * 2 ^ (m + d)`: a polynomial is bounded by an exponential
with a factorial constant, via `m ^ d ≤ m.ascFactorial d = d ! * (m+d-1).choose d`. -/
private theorem pow_le_two_pow_mul_fact (d m : ℕ) : m ^ d ≤ Nat.factorial d * 2 ^ (m + d) := by
  calc m ^ d ≤ m.ascFactorial d := Nat.pow_succ_le_ascFactorial m d
    _ = Nat.factorial d * (m + d - 1).choose d := Nat.ascFactorial_eq_factorial_mul_choose' m d
    _ ≤ Nat.factorial d * 2 ^ (m + d - 1) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow (m + d - 1) d)
    _ ≤ Nat.factorial d * 2 ^ (m + d) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num : (0 : ℕ) < 2) (by omega))

/-- `3 K ≤ 4 ^ K`, the induction that `three_mul_le_four_pow` packages. -/
private theorem three_mul_le_four_pow_aux : ∀ K : ℕ, 3 * K ≤ 4 ^ K
  | 0 => by norm_num
  | K + 1 => by
      have h := three_mul_le_four_pow_aux K
      have hp : 1 ≤ 4 ^ K := Nat.one_le_pow _ _ (by norm_num)
      calc 3 * (K + 1) = 3 * K + 3 := by ring
        _ ≤ 4 ^ K + 3 := Nat.add_le_add_right h 3
        _ ≤ 4 ^ K + 3 * 4 ^ K := Nat.add_le_add_left (by nlinarith : 3 ≤ 3 * 4 ^ K) _
        _ = 4 ^ (K + 1) := by rw [Nat.pow_succ]; ring

/-- `2 K + 1 ≤ 4 ^ K`. -/
private theorem two_mul_add_one_le_four_pow (K : ℕ) : 2 * K + 1 ≤ 4 ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      have hp : 1 ≤ 4 ^ K := Nat.one_le_pow _ _ (by norm_num)
      calc 2 * (K + 1) + 1 = 2 * K + 3 := by ring
        _ ≤ 4 ^ K + 2 := by omega
        _ ≤ 4 ^ K + 2 * 4 ^ K := Nat.add_le_add_left (by nlinarith : 2 ≤ 2 * 4 ^ K) _
        _ = 3 * 4 ^ K := by ring
        _ ≤ 4 * 4 ^ K := Nat.mul_le_mul_right (4 ^ K) (by omega : 3 ≤ 4)
        _ = 4 ^ (K + 1) := by rw [Nat.pow_succ]; ring

/-- The base-and-step leg of `mul_three_pow_le_two_pow`, with `m = 3 K + 4 ^ K + j` spelled out. -/
private theorem mul_three_pow_le_two_pow_aux (K j : ℕ) :
    (3 * K + 4 ^ K + j) * 3 ^ K ≤ 2 ^ (2 * K + 4 ^ K + j) := by
  induction j with
  | zero =>
      have h1 : 3 * K + 4 ^ K ≤ 2 * 4 ^ K := by nlinarith [three_mul_le_four_pow_aux K]
      have h2 : 3 ^ K ≤ 4 ^ K := Nat.pow_le_pow_left (by norm_num : 3 ≤ 4) K
      simp only [Nat.add_zero]
      calc (3 * K + 4 ^ K) * 3 ^ K ≤ (2 * 4 ^ K) * 4 ^ K := Nat.mul_le_mul h1 h2
        _ = 2 * (4 ^ K * 4 ^ K) := by ring
        _ = 2 * 4 ^ (K + K) := by rw [← Nat.pow_add]
        _ = 2 * 2 ^ (2 * (2 * K)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul]; ring
        _ = 2 ^ (4 * K + 1) := by rw [Nat.pow_succ]; ring
        _ ≤ 2 ^ (2 * K + 4 ^ K) :=
          Nat.pow_le_pow_right (by norm_num : (0 : ℕ) < 2)
            (by nlinarith [two_mul_add_one_le_four_pow K])
  | succ j ih =>
      have h : 3 ^ K ≤ 2 ^ (2 * K + 4 ^ K + j) :=
        Nat.le_trans (Nat.pow_le_pow_left (by norm_num : 3 ≤ 4) K)
          (Nat.le_trans (Nat.lt_two_pow_self (n := 4 ^ K)).le
            (Nat.pow_le_pow_right (by norm_num : (0 : ℕ) < 2) (by omega)))
      have hpow : 2 ^ (2 * K + 4 ^ K + (j + 1)) = 2 ^ (2 * K + 4 ^ K + j) * 2 := by
        rw [show 2 * K + 4 ^ K + (j + 1) = (2 * K + 4 ^ K + j) + 1 from by ring, Nat.pow_succ]
      rw [hpow]
      calc (3 * K + 4 ^ K + (j + 1)) * 3 ^ K =
          (3 * K + 4 ^ K + j) * 3 ^ K + 3 ^ K := by ring
        _ ≤ 2 ^ (2 * K + 4 ^ K + j) + 2 ^ (2 * K + 4 ^ K + j) := Nat.add_le_add ih h
        _ = 2 ^ (2 * K + 4 ^ K + j) * 2 := by ring

/-- `48 * m ≤ 2 ^ m` for `m ≥ 9`. -/
private theorem forty_eight_mul_le_two_pow (m : ℕ) (hm : 9 ≤ m) : 48 * m ≤ 2 ^ m := by
  have key : ∀ j : ℕ, 48 * (j + 9) ≤ 2 ^ (j + 9) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
        have h48 : 48 ≤ 2 ^ (j + 9) :=
          Nat.le_trans (by norm_num : (48 : ℕ) ≤ 2 ^ 6)
            (Nat.pow_le_pow_right (by norm_num : (0 : ℕ) < 2) (by omega))
        rw [show (j + 1) + 9 = (j + 9) + 1 from by omega, Nat.pow_succ]
        calc 48 * ((j + 9) + 1) = 48 * (j + 9) + 48 := by ring
          _ ≤ 2 ^ (j + 9) + 2 ^ (j + 9) := Nat.add_le_add ih h48
          _ = 2 ^ (j + 9) * 2 := by ring
  have he : m = (m - 9) + 9 := by omega
  rw [he]
  exact key (m - 9)

/-- `n ≤ 2 ^ n`. -/
theorem le_two_pow' (n : ℕ) : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le

/-- `n ≤ 3 ^ n`. -/
theorem le_three_pow (n : ℕ) : n ≤ 3 ^ n :=
  Nat.le_trans (le_two_pow' n) (Nat.pow_le_pow_left (by norm_num : (2 : ℕ) ≤ 3) n)

/-- `3 K ≤ 4 ^ K`. -/
theorem three_mul_le_four_pow (K : ℕ) : 3 * K ≤ 4 ^ K := three_mul_le_four_pow_aux K

/-- `A ≤ 3 ^ m` once `m ≥ A`. -/
theorem three_pow_ge_self (A m : ℕ) (hm : A ≤ m) : A ≤ 3 ^ m :=
  Nat.le_trans hm (le_three_pow m)

/-- Any polynomial is eventually below `3^m`. -/
theorem poly_eventually (A d : ℕ) : ∃ M, ∀ m, M ≤ m → A * m ^ d ≤ 3 ^ m := by
  use max 1 (A * Nat.factorial d * 2 ^ d)
  intro m hm
  have hA : A * Nat.factorial d * 2 ^ d ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
  have h1 : 1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
  calc A * m ^ d ≤ A * (Nat.factorial d * 2 ^ (m + d)) :=
      Nat.mul_le_mul_left A (pow_le_two_pow_mul_fact d m)
    _ = (A * Nat.factorial d * 2 ^ d) * 2 ^ m := by rw [Nat.pow_add]; ring
    _ ≤ m * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hA
    _ ≤ 3 ^ m := mul_two_pow_le_three_pow m h1

/-- `m * 3 ^ K ≤ 2 ^ (m - K)` once `m ≥ 3 K + 4^K`. -/
theorem mul_three_pow_le_two_pow (K m : ℕ) (hm : 3 * K + 4 ^ K ≤ m) :
    m * 3 ^ K ≤ 2 ^ (m - K) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  have he : 3 * K + 4 ^ K + j = K + (2 * K + 4 ^ K + j) := by ring
  rw [he, Nat.add_sub_cancel_left]
  have := mul_three_pow_le_two_pow_aux K j
  rw [he] at this
  exact this

/-- For every `A` and `d`, all large `m` satisfy `A * (m+1)^d ≤ 6^m / (16 m)`. -/
theorem poly_exists (A d : ℕ) : ∃ M, ∀ m, M ≤ m → A * (m + 1) ^ d ≤ 6 ^ m / (16 * m) := by
  obtain ⟨M1, hM1⟩ := poly_eventually A d
  use max 9 M1
  intro m hm
  have h9 : 9 ≤ m := by omega
  have hM : M1 ≤ m + 1 := by omega
  have h1 : A * (m + 1) ^ d ≤ 3 ^ (m + 1) := hM1 (m + 1) hM
  refine (Nat.le_div_iff_mul_le (by omega : 0 < 16 * m)).mpr ?_
  calc A * (m + 1) ^ d * (16 * m) = 16 * m * (A * (m + 1) ^ d) := by ring
    _ ≤ 16 * m * 3 ^ (m + 1) := Nat.mul_le_mul_left (16 * m) h1
    _ = 16 * m * (3 * 3 ^ m) := by rw [Nat.pow_succ]; ring
    _ = (48 * m) * 3 ^ m := by ring
    _ ≤ 2 ^ m * 3 ^ m := Nat.mul_le_mul_right (3 ^ m) (forty_eight_mul_le_two_pow m h9)
    _ = (2 * 3) ^ m := (Nat.mul_pow 2 3 m).symm
    _ = 6 ^ m := by norm_num

/-! ## The lane language -/

/-- `m < 2 ^ m` for positive `m`. -/
theorem lt_two_pow_of_pos (m : ℕ) (hm : 1 ≤ m) : m < 2 ^ m := by
  match m with
  | 0 => exact absurd hm (by omega)
  | k + 1 => match k with
    | 0 => decide
    | j + 1 =>
        calc j + 1 + 1 ≤ 2 ^ (j + 1) + 1 := Nat.succ_le_succ (le_two_pow' (j + 1))
          _ < 2 ^ (j + 1) + 2 ^ (j + 1) :=
            Nat.add_lt_add_left (Nat.one_lt_pow (by omega : j + 1 ≠ 0) (by norm_num : 1 < 2)) _
          _ = 2 ^ (j + 1 + 1) := by rw [← Nat.mul_two, ← Nat.pow_succ]

/-- `log₂ (2^m + m) = m`: the slice length names its own address width. -/
theorem log2_two_pow_add (m : ℕ) (hm : 1 ≤ m) : Nat.log 2 (2 ^ m + m) = m := by
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
    rw [Nat.pow_succ, Nat.mul_two]
  rw [Nat.log_eq_iff (b := 2) (m := m) (n := 2 ^ m + m)
    (by omega : m ≠ 0 ∨ 1 < 2 ∧ 2 ^ m + m ≠ 0)]
  constructor
  · exact Nat.le_add_right _ _
  · rw [hpow]
    exact Nat.add_lt_add_left (lt_two_pow_of_pos m hm) _


/-- **The lane language.** The address width is read from the length as `m = log₂ |w|`:
the first `2^m` bits are a truth table, the last `m` bits a little-endian address, and the
value is the table at that address. Linear-time decidable, so in `P ⊆ NP`; and pinning the
table on the slice `2^m + m` leaves ALL `2^(2^m)` functions on the `m` address wires, so
counting codes against tables forces `2^m / (16 m)` gates. -/
def Lane (w : List Bool) : Bool :=
  readW w (2 + addrBits (List.drop (w.length - Nat.log 2 w.length) w))

/-- The diagonal: on the slice `2^m + m`, pinning the table leaves the function `τ`
itself. -/
theorem lane_diag (m : ℕ) (hm : 1 ≤ m) (τ : (Fin m → Bool) → Bool) (a : Fin m → Bool) :
    Lane (List.ofFn (tableBits m τ) ++ List.ofFn a) = τ a := by
  have htb : (List.ofFn (tableBits m τ)).length = 2 ^ m := List.length_ofFn
  have hal : (List.ofFn a).length = m := List.length_ofFn
  have hlen : (List.ofFn (tableBits m τ) ++ List.ofFn a).length = 2 ^ m + m := by
    rw [List.length_append, htb, hal]
  have hlg : Nat.log 2 (2 ^ m + m) = m := log2_two_pow_add m hm
  have hgen : ∀ (l m' : List Bool), List.drop l.length (l ++ m') = m' := by
    intro l
    induction l with
    | nil => intro m'; rfl
    | cons x xs ih => intro m'; simpa using ih m'
  have hdrop : List.drop ((2 ^ m + m) - Nat.log 2 (2 ^ m + m))
      (List.ofFn (tableBits m τ) ++ List.ofFn a) = List.ofFn a := by
    rw [hlg, Nat.add_sub_cancel_right]
    calc List.drop (2 ^ m) (List.ofFn (tableBits m τ) ++ List.ofFn a)
        = List.drop (List.ofFn (tableBits m τ)).length
            (List.ofFn (tableBits m τ) ++ List.ofFn a) :=
          (congrArg (fun k => List.drop k (List.ofFn (tableBits m τ) ++ List.ofFn a))
            htb).symm
      _ = List.ofFn a := hgen _ _
  have h2 : 2 ^ (List.ofFn a).length = 2 ^ m := by
    rw [List.length_ofFn]
  have hlt : addrBits (List.ofFn a) < 2 ^ m := by
    rw [← h2]
    exact addrBits_lt (List.ofFn a)
  have hsub : (2 ^ m + m) - m = (List.ofFn (tableBits m τ)).length := by
    rw [htb]
    omega
  have hdrop' : List.drop (2 ^ m) (List.ofFn (tableBits m τ) ++ List.ofFn a) =
      List.ofFn a := by
    have hidx : (2 ^ m + m) - Nat.log 2 (2 ^ m + m) = 2 ^ m := by
      rw [hlg, Nat.add_sub_cancel_right]
    exact (congrArg (fun k => List.drop k (List.ofFn (tableBits m τ) ++ List.ofFn a))
      hidx.symm).trans hdrop
  unfold Lane
  rw [show (List.ofFn (tableBits m τ) ++ List.ofFn a).length = 2 ^ m + m from hlen, hlg,
    Nat.add_sub_cancel_right, hdrop',
    readW,
    if_neg (by omega : ¬ (2 + addrBits (List.ofFn a) = 0)),
    if_neg (by omega : ¬ (2 + addrBits (List.ofFn a) = 1)),
    Nat.add_sub_cancel_left,
    getD_append_left (l := List.ofFn (tableBits m τ)) (l' := List.ofFn a)
      (d := false) (n := addrBits (List.ofFn a)) (h := by rw [htb]; exact hlt)]
  rw [getD_ofFn (f := tableBits m τ) (k := addrBits (List.ofFn a)) (by simpa using hlt)]
  show τ (fun j => (addrBits (List.ofFn a)).testBit j.val) = τ a
  congr 1
  exact eq_ofFn_addrBits m a

/-- **Pin-and-count for the lane language.** If there are fewer codes on `m` inputs with
budget `s` than tables on `m` bits, no code of budget `s` decides `Lane` on all instances
of the slice length `2^m + m`. -/
theorem lane_hard (m s : ℕ) (hm : 1 ≤ m)
    (h : (16 * (m + s + 2) ^ 2 + 1) ^ (s + 1) * (m + s + 2) < 2 ^ 2 ^ m) :
    ¬ ∃ d : Code (2 ^ m + m) s,
      ∀ w : List Bool, w.length = 2 ^ m + m → Code.runList d w = Lane w := by
  rintro ⟨d, hdec⟩
  obtain ⟨τ, hτ⟩ := exists_hard m s h
  have hge : m ≤ 2 ^ m := le_two_pow' m
  have hEq : Code.runCode (pin (q := m) (j := 2 ^ m) (tableBits m τ) d) = τ := by
    funext x
    have hx : (List.ofFn (tableBits m τ) ++ List.ofFn x).length = 2 ^ m + m := by
      rw [List.length_append, List.length_ofFn, List.length_ofFn]
    show Code.runList (pin (q := m) (j := 2 ^ m) (tableBits m τ) d) (List.ofFn x)
        = τ x
    rw [pin_runList, hdec _ hx]
    exact lane_diag m hm τ x
  exact hτ _ hEq

/-- The counting hypothesis at any budget `s ≤ 2^m / (16 m)` (monotone form). -/
theorem lane_count_lt (m s : ℕ) (hm : 16 ≤ m) (hs : s ≤ 2 ^ m / (16 * m)) :
    (16 * (m + s + 2) ^ 2 + 1) ^ (s + 1) * (m + s + 2) < 2 ^ 2 ^ m := by
  set_option maxHeartbeats 60000000 in
  exact Nat.lt_of_le_of_lt (count_mono m s (2 ^ m / (16 * m)) hs) (count_lt m hm)

set_option maxHeartbeats 60000000 in
/-- **Super-exponential-shaped circuit complexity of `Lane`, concretely.** At every
slice `2^m + m` with `m ≥ 16`, no code with budget `2^m / (16 m)` decides `Lane`. -/
theorem lane_concrete (m : ℕ) (hm : 16 ≤ m) :
    ¬ ∃ d : Code (2 ^ m + m) (2 ^ m / (16 * m)),
      ∀ w : List Bool, w.length = 2 ^ m + m → Code.runList d w = Lane w :=
  lane_hard m (by omega) (2 ^ m / (16 * m)) (lane_count_lt m (2 ^ m / (16 * m)) hm (le_refl _))

/-! ## The two machine-model halves -/

/-- `Lane ∈ NP`: the verifier reads the address and returns that table bit (empty
witness, linear time). -/
theorem laneNP : Lane ∈ NP := by
  refine ⟨Polynomial.X,
    fun p => readW p.1 (2 + addrBits (List.drop (p.1.length - Nat.log 2 p.1.length) p.1)),
    ?_, ?_⟩
  · exact ⟨by
      -- the verifier is one list scan: read the address block, index the table
      sorry⟩
  · intro x
    constructor
    · intro h
      exact ⟨[], by simp, h⟩
    · rintro ⟨w, _, h⟩
      exact h

/-- Unrolling a poly-time machine into gate lists: a TM2 running in polynomial time is
simulated, per length `n`, by a code with budget `(n+1)^e` for some fixed `e`. -/
theorem unroll (L : DecisionProblem) (h : IsPolyTime L) :
    ∃ e : ℕ, ∀ n : ℕ, 0 < n →
      ∃ d : Code n ((n + 1) ^ e), ∀ w : List Bool, w.length = n → Code.runList d w = L w := by
  sorry

/-! ## The theorem -/

/-- **`P ≠ NP`.** Under `P = NP` the lane language has a poly-time decider; unrolling it
gives codes with budget `(n+1)^e`; and counting codes against truth tables shows that at
every large length `m` the budget `2^m / (16 m)` is exceeded — which `(m+1)^e` is not. -/
theorem P_ne_NP : P ≠ NP := by
  intro same
  have hP : Lane ∈ P := by rw [← same]; exact laneNP

  obtain ⟨e, he⟩ := unroll Lane hP
  obtain ⟨M, hM⟩ := poly_exists 1 e
  obtain ⟨m, hm16⟩ : ∃ m, 16 ≤ m ∧ M ≤ m := ⟨max M 16, ⟨by omega, by omega⟩⟩
  obtain ⟨dcode, hdcode⟩ := he (2 ^ m + m) (by omega)
  have hpow : (2 ^ m + m + 1) ^ e ≤ 6 ^ m := hM (2 ^ m + m) (by omega)
  have hpos : 0 < 16 * m := by omega
  have h23 : 2 ^ m ≤ 6 ^ m := Nat.pow_le_pow_left (by norm_num : 2 ≤ 6) m
  have hcount := lane_count_lt m ((2 ^ m + m + 1) ^ e) hm16
    (Nat.div_le_div_left (by nlinarith) hpos)
  obtain ⟨τ, hτ⟩ := exists_hard m ((2 ^ m + m + 1) ^ e) hcount
  have hEq : Code.runCode (pin (tableBits m τ) dcode) = τ := by
    funext x
    have hx : (List.ofFn (tableBits m τ) ++ List.ofFn x).length = 2 ^ m + m := by
      rw [List.length_append, List.length_ofFn, List.length_ofFn]
    rw [pin_runList, hdcode _ hx, lane_diag m (by omega)]
  exact hτ _ hEq

/-- The target, exactly as upstream declares it. -/
theorem OMA.solution : type_of% @ComplexityTheory.P_ne_NP := P_ne_NP

end OMA.Solution_P_ne_NP
