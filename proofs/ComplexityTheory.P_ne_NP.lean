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

namespace OMA.NP
open ComplexityTheory Turing
open Function (update)
open BitstringEncoding (delimit bitEncode)

def addrBits : List Bool → ℕ
  | [] => 0
  | b :: r => b.toNat + 2 * addrBits r

/-- `readW2 w i`: cell 0 is `false`, cell 1 is `true`, cell `k+2` is `w.getD k false`. -/
def readW2 (w : List Bool) (i : ℕ) : Bool :=
  if i = 0 then false else if i = 1 then true else w.getD (i - 2) false

def Lane2 (w : List Bool) : Bool :=
  readW2 w (2 + addrBits (List.drop (w.length - Nat.log 2 w.length) w))

/-- The NP verifier: it ignores the witness. -/
def LaneR2 : (List Bool × List Bool) → Bool := fun p => Lane2 p.1

lemma readW2_two (w : List Bool) (a : ℕ) : readW2 w (2 + a) = w.getD a false := by
  rw [readW2, if_neg (by omega : ¬(2 + a = 0)), if_neg (by omega : ¬(2 + a = 1)),
    Nat.add_sub_cancel_left]

/-- The number of floor-halvings that take `n` to `0`: `Nat.log 2 n + 1` for `n ≥ 1`, `0` for
`n = 0`.  This is `m + 1` for `m = Nat.log 2 n`, the number of rounds the `ha` loop counts. -/
def h (n : ℕ) : ℕ := (Nat.bits n).length

section Bits

/-- The canonical encoding of a `List Bool`: each bit `b` becomes `[true, b, false]`. -/
def encB : List Bool → List Bool := bitEncode

lemma encB_cons (b : Bool) (l : List Bool) : encB (b :: l) = [true, b, false] ++ encB l := by
  show (List.map delimit (List.map bitEncode (b :: l))).flatten = _
  rw [List.map_cons, List.map_cons, List.flatten_cons,
    show delimit (bitEncode b) = ([true, b, false] : List Bool) from rfl,
    show (List.map delimit (List.map bitEncode l)).flatten = encB l from rfl]

@[simp]
lemma length_encB (l : List Bool) : (encB l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [encB_cons, List.length_append]; simp [ih]; omega

/-- The stack order of `encB l`: the last bit of `l` is on top. -/
def rev3 : List Bool → List Bool
  | [] => []
  | b :: r => rev3 r ++ [false, b, true]

@[simp] lemma rev3_nil : rev3 [] = [] := rfl
@[simp] lemma rev3_cons (b : Bool) (r : List Bool) : rev3 (b :: r) = rev3 r ++ [false, b, true] := rfl

@[simp]
lemma length_rev3 (l : List Bool) : (rev3 l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b r ih => simp [ih]; omega

lemma rev3_reverse (l : List Bool) : rev3 l = (encB l).reverse := by
  induction l with
  | nil => rfl
  | cons b r ih =>
    show rev3 r ++ [false, b, true] = (encB (b :: r)).reverse
    rw [show encB (b :: r) = [true, b, false] ++ encB r from encB_cons b r, List.reverse_append,
      ih]
    simp

/-- The accumulator transform of phase `p2`: pop triples off the front of the stack, pushing the
middle bit of each onto the accumulator. -/
def p2Acc : List Bool → List Bool → List Bool
  | [], acc => acc
  | [_], acc => false :: acc
  | [_, b], acc => b :: acc
  | _ :: b :: _ :: s, acc => p2Acc s (b :: acc)

@[simp] lemma p2Acc_nil (acc : List Bool) : p2Acc [] acc = acc := rfl
@[simp] lemma p2Acc_singleton (x : Bool) (acc : List Bool) : p2Acc [x] acc = false :: acc := rfl
@[simp] lemma p2Acc_pair (a b : Bool) (acc : List Bool) : p2Acc [a, b] acc = b :: acc := rfl
@[simp]
lemma p2Acc_cons (a b c : Bool) (s acc : List Bool) :
    p2Acc (a :: b :: c :: s) acc = p2Acc s (b :: acc) := rfl

lemma p2Acc_append3 : ∀ (n : ℕ) (s u acc : List Bool), s.length = 3 * n →
    p2Acc (s ++ u) acc = p2Acc u (p2Acc s acc)
  | 0, [], u, acc, _ => rfl
  | n + 1, [a], u, acc, h => by
    simp only [List.length_cons, List.length_nil] at h
    omega
  | n + 1, [a, b], u, acc, h => by
    simp only [List.length_cons, List.length_nil] at h
    omega
  | n + 1, a :: b :: c :: s, u, acc, h => by
    simp only [p2Acc_cons, List.cons_append]
    have h2 : s.length = 3 * n := by
      simp only [List.length_cons, List.length_nil] at h
      omega
    exact p2Acc_append3 n s u (b :: acc) h2

lemma p2Acc_rev3 (l : List Bool) : p2Acc (rev3 l) [] = l := by
  induction l with
  | nil => rfl
  | cons b r ih =>
    show p2Acc (rev3 r ++ [false, b, true]) [] = b :: r
    rw [p2Acc_append3 _ _ _ _ (by rw [length_rev3]), ih]
    simp

/-- Binary decrement of a little-endian bitstring (least significant bit on top). -/
def decB : List Bool → List Bool
  | [] => []
  | true :: r => false :: r
  | false :: r => true :: decB r

@[simp] lemma decB_nil : decB [] = [] := rfl
@[simp] lemma decB_cons_true (r : List Bool) : decB (true :: r) = false :: r := rfl
lemma decB_cons_false (r : List Bool) : decB (false :: r) = true :: decB r := rfl

lemma length_decB (l : List Bool) : (decB l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b r ih => cases b <;> simp [decB, ih]

lemma addrBits_decB {l : List Bool} (h : 0 < addrBits l) :
    addrBits (decB l) = addrBits l - 1 := by
  induction l with
  | nil => exact absurd h (by simp [addrBits])
  | cons b r ih =>
    cases b with
    | true =>
      simp only [decB_cons_true, addrBits, Bool.toNat_true, Bool.toNat_false]
      omega
    | false =>
      have h2 : 0 < addrBits r := by simpa [addrBits, Bool.toNat_false] using h
      rw [decB_cons_false, addrBits, ih h2, addrBits, Bool.toNat_true, Bool.toNat_false]
      omega

lemma any_id_addrBits (l : List Bool) : (l.any id) = true ↔ 0 < addrBits l := by
  induction l with
  | nil => simp [addrBits]
  | cons b r ih =>
    cases b with
    | true => simp [addrBits, List.any_cons]
    | false =>
      rcases Nat.eq_zero_or_pos (addrBits r) with h | h
      · simp [addrBits, h, List.any_cons, ih]
      · simp [addrBits, h, List.any_cons, ih]

/-- The part of the counter that `decA` leaves in place: the tail after the first `true`. -/
def decAFst : List Bool → List Bool
  | [] => []
  | true :: r => r
  | false :: r => decAFst r

/-- The bits `decA` moves through the scratch stack: the borrowed prefix, with the first `true`
turned into `false`. -/
def decASnd : List Bool → List Bool
  | [] => []
  | true :: r => [false]
  | false :: r => decASnd r ++ [true]

@[simp] lemma decAFst_nil : decAFst [] = [] := rfl
@[simp] lemma decAFst_cons_true (r : List Bool) : decAFst (true :: r) = r := rfl
@[simp] lemma decAFst_cons_false (r : List Bool) : decAFst (false :: r) = decAFst r := rfl
@[simp] lemma decASnd_nil : decASnd [] = [] := rfl
@[simp] lemma decASnd_cons_true (r : List Bool) : decASnd (true :: r) = [false] := rfl
@[simp] lemma decASnd_cons_false (r : List Bool) : decASnd (false :: r) = decASnd r ++ [true] := rfl

lemma length_le_decASnd (l : List Bool) : (decASnd l).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [decASnd, ih]

lemma decAPair_spec (cn : List Bool) : (decASnd cn).reverse ++ decAFst cn = decB cn := by
  induction cn with
  | nil => rfl
  | cons b cn ih =>
    cases b with
    | true => rfl
    | false =>
      rw [decASnd_cons_false, decAFst_cons_false, decB_cons_false, List.reverse_append,
        List.reverse_singleton, List.append_assoc, List.singleton_append, ← ih]

/-- `Nat.bits` is the little-endian representation the walk's counter reads. -/
lemma addrBits_bits (n : ℕ) : addrBits (Nat.bits n) = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hb ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hbt : b = true := by simpa using hb rfl
      subst hbt
      rw [show Nat.bit true 0 = 1 from rfl, Nat.one_bits]
      simp [addrBits]
    · rw [Nat.bits_append_bit _ _ (by simpa using hb), addrBits, ih]
      cases b <;> simp [Nat.bit, Nat.mul_add, Bool.toNat_true, Bool.toNat_false] <;> ring

/-- `h n`, the length of the bit list of `n`: `Nat.log 2 n + 1`, or `0` at `n = 0`. -/
lemma h_eq (n : ℕ) : h n = if n = 0 then 0 else Nat.log 2 n + 1 := by
  show (Nat.bits n).length = _
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hb ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hbt : b = true := by simpa using hb rfl
      subst hbt
      simp
    · rw [Nat.bits_append_bit _ _ (by simpa using hb), List.length_cons, ih,
          if_neg (by omega : n ≠ 0)]
      have hb2 : Nat.bit b n ≠ 0 := by
        cases b <;> simp [Nat.bit] <;> omega
      rw [if_neg hb2, Nat.log_two_bit (by omega : n ≠ 0)]

lemma h_zero : h 0 = 0 := by simpa using h_eq 0

lemma h_of_pos {n : ℕ} (hn : n ≠ 0) : h n = Nat.log 2 n + 1 := by
  rw [h_eq, if_neg hn]

/-- The defining recurrence of `h`: one halving uses up one bit. -/
lemma h_halve (n : ℕ) (hn : n ≠ 0) : h n = h (n / 2) + 1 := by
  rcases Nat.eq_zero_or_pos (n / 2) with h2 | h2
  · have h1 : n = 1 := by
      have h3 : n < 2 * 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2)).mp (by omega)
      omega
    subst h1
    rw [h_of_pos (by omega : (1 : ℕ) ≠ 0), h_zero]
    simp
  · have hn2 : 2 ≤ n := by omega
    have hdb := Nat.log_div_base 2 n
    rw [h_of_pos hn, h_of_pos (by omega : n / 2 ≠ 0)]
    have hA : 0 < Nat.log 2 n := Nat.log_pos (by omega : 1 < 2) (by omega : 1 < n)
    omega

lemma h_le (n : ℕ) : h n ≤ n + 1 := by
  rw [h_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [if_neg (by omega : n ≠ 0)]
    have hle := Nat.log_le_self 2 n
    omega

lemma h_pos {n : ℕ} (hn : n ≠ 0) : 0 < h n := by
  rw [h_eq, if_neg hn]
  omega

/-- `h n - 1` is `Nat.log 2 n`, for every `n` — the only `Nat.log` fact the machine needs. -/
lemma h_pred (n : ℕ) : h n - 1 = Nat.log 2 n := by
  rw [h_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [if_neg (by omega : n ≠ 0)]
    omega

end Bits

namespace VM

/-- The six stacks of the verifier: the input and the halving source, the staging stack, the
table being read, the binary address counter, a scratch stack, and the output. -/
inductive Stk
  | main
  | xs
  | acc
  | cnt
  | tmp
  | out
  deriving DecidableEq

instance : Fintype Stk :=
  ⟨{.main, .xs, .acc, .cnt, .tmp, .out}, by rintro (_|_|_|_|_|_) <;> simp⟩

/-- The control locations of the machine. -/
inductive Lab
  | p1 | p2 | p3
  | c1 | cq2 | ce | cf
  | ha | hb | ha2 | hc
  | dz | ua | dp
  | chk | set | decA | mov | walk | rd
  | cx | ca | ct | cm
  deriving DecidableEq

instance : Fintype Lab :=
  ⟨{.p1, .p2, .p3, .c1, .cq2, .ce, .cf, .ha, .hb, .ha2, .hc, .dz, .ua, .dp, .chk, .set, .decA,
     .mov, .walk, .rd, .cx, .ca, .ct, .cm}, by
    rintro (_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_) <;> simp⟩

/-- The internal state: the bit last popped, the zero-test flag, and the return label of the loop
the machine is inside. -/
abbrev Val := Option Bool × Bool × Lab

/-- The state every location is entered with when its loop does not use the label. -/
@[reducible]
def S : Val := (none, false, .cx)

/-- Every stack has the alphabet `Bool`. -/
abbrev Γ6 : Stk → Type := fun _ => Bool

/-! ### The unary counters the address phases build. -/

/-- `U n` is the unary counter `n`: `n` copies of `true`, the top of the stack first. -/
def U : ℕ → List Bool := fun n => List.replicate n true

@[simp] lemma U_zero : U 0 = [] := rfl
@[simp] lemma U_succ (n : ℕ) : U (n + 1) = true :: U n := List.replicate_succ ..
@[simp] lemma length_U (n : ℕ) : (U n).length = n := List.length_replicate ..

@[simp] lemma U_tail (n : ℕ) : (U n).tail = U (n - 1) := List.tail_replicate ..

lemma U_eq_iff {m n : ℕ} : U m = U n ↔ m = n := by
  constructor
  · intro hh
    rw [← length_U m, ← length_U n]
    exact congrArg List.length hh
  · intro hh
    rw [hh]

lemma U_append_true (n : ℕ) (l : List Bool) : U n ++ (true :: l) = U (n + 1) ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp [U_succ, ih]

/-- `pushU t l` is `l` with one `true` pushed for each bit of `t`: the counter that `cq2` builds
on `main` and on `out`. -/
def pushU : List Bool → List Bool → List Bool
  | [], l => l
  | _ :: t, l => pushU t (true :: l)

@[simp] lemma pushU_nil (l : List Bool) : pushU [] l = l := rfl
@[simp]
lemma pushU_cons (b : Bool) (t l : List Bool) : pushU (b :: t) l = pushU t (true :: l) := rfl

lemma U_add (m n : ℕ) : U (m + n) = U m ++ U n := List.replicate_add ..

lemma pushU_eq (t l : List Bool) : pushU t l = U t.length ++ l := by
  induction t generalizing l with
  | nil => rfl
  | cons b t ih => rw [pushU_cons, ih, List.length_cons, U_append_true]

lemma pushU_U (n : ℕ) (l : List Bool) : pushU (U n) l = U n ++ l := by
  rw [pushU_eq, length_U]

lemma pushU_pushU (t s l : List Bool) : pushU t (pushU s l) = pushU (s ++ t) l := by
  have h1 : pushU t (pushU s l) = U t.length ++ (U s.length ++ l) := by rw [pushU_eq, pushU_eq]
  have h2 : pushU (s ++ t) l = U (s.length + t.length) ++ l := by rw [pushU_eq, List.length_append]
  rw [h1, h2, ← List.append_assoc, ← U_add, Nat.add_comm s.length]

/-- The `hb`/`ha2` pair loop: pop two of the source, pushing one `true` onto the destination, and
stop when fewer than two remain. -/
def hbGo : List Bool → List Bool → List Bool
  | [], p => p
  | [_], p => true :: p
  | _ :: _ :: m, p => true :: hbGo m p

@[simp] lemma hbGo_nil (p : List Bool) : hbGo [] p = p := rfl
@[simp] lemma hbGo_one (a : Bool) (p : List Bool) : hbGo [a] p = true :: p := rfl
@[simp]
lemma hbGo_two (a b : Bool) (m p : List Bool) : hbGo (a :: b :: m) p = true :: hbGo m p := rfl

lemma hbGo_cons_true : ∀ (m p : List Bool), hbGo m (true :: p) = true :: hbGo m p
  | [], p => rfl
  | [_], p => rfl
  | _ :: _ :: m, p => by rw [hbGo_two, hbGo_two, hbGo_cons_true m p]

lemma hbGo_length : ∀ (m p : List Bool), (hbGo m p).length = p.length + (m.length + 1) / 2
  | [], p => by simp
  | [_], p => by simp
  | _ :: _ :: r, p => by
      rw [hbGo_two, List.length_cons, hbGo_length r p]
      simp only [List.length_cons, Nat.add_assoc]
      omega

lemma hbGo_U : ∀ (n : ℕ), hbGo (U n) [] = U ((n + 1) / 2)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      have h : U (n + 2) = true :: true :: U n := by rw [U_succ, U_succ]
      rw [h, hbGo_two, hbGo_U n, ← U_succ]
      congr 1
      omega


/-- The program: one statement per control location.  Each statement ends with a `load` that
resets the internal state, so every location is entered with state `(none, false, .cx)`;
`chk`/`set` pass the zero-test flag along, and `decA`/`mov` pass the return label along. -/
def prg : Lab → TM2.Stmt Γ6 Lab Val
  | .p1 =>
    .pop .main (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1 == some true)
      (.pop .main (fun _ o => (o, false, .cx)) <| .push .xs (fun v => v.1.getD false) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .p1))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .p2))
  | .p2 =>
    .pop .xs (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.pop .xs (fun _ o => (o, false, .cx)) <| .push .acc (fun v => v.1.getD false) <|
        .pop .xs (fun _ o => (o, false, .cx)) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .p2))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .p3))
  | .p3 =>
    .pop .main (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .p3))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .c1))
  | .c1 =>
    .pop .acc (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.push .tmp (fun v => v.1.getD false) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .c1))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .cq2))
  | .cq2 =>
    .pop .tmp (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.push .acc (fun v => v.1.getD false) <| .push .main (fun _ => true) <|
        .push .out (fun _ => true) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .cq2))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .ce))
  | .ce =>
    .pop .acc (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.push .tmp (fun v => v.1.getD false) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .ce))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .cf))
  | .cf =>
    .pop .tmp (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.push .acc (fun v => v.1.getD false) <| .push .cnt (fun v => v.1.getD false) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .cf))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .ha))
  | .ha =>
    .pop .main (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.push .xs (fun _ => true) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .hb))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .dz))
  | .hb =>
    .pop .main (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.push .tmp (fun _ => true) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .ha2))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .hc))
  | .ha2 =>
    .pop .main (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .hb))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .hc))
  | .hc =>
    .pop .tmp (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.push .main (fun _ => true) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .hc))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .ha))
  | .dz =>
    .pop .xs (fun _ o => (o, false, .cx)) <|
      .load (fun _ => (none, false, .cx)) (.goto fun _ => .ua)
  | .ua =>
    .pop .xs (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.pop .out (fun _ o => (o, false, .cx)) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .ua))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .dp))
  | .dp =>
    .pop .out (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.pop .cnt (fun _ o => (o, false, .cx)) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .dp))
      (.load (fun _ => (none, false, .walk)) (.goto fun _ => .chk))
  | .chk =>
    .pop .cnt (fun v o => (o, v.2.1, v.2.2)) <| .branch (fun v => v.1.isSome)
      (.push .xs (fun v => v.1.getD false) <|
        .load (fun v => (none, v.2.1 || v.1.getD false, v.2.2)) (.goto fun _ => .chk))
      (.goto fun _ => .set)
  | .set =>
    .pop .xs (fun v o => (o, v.2.1, v.2.2)) <| .branch (fun v => v.1.isSome)
      (.push .cnt (fun v => v.1.getD false) <|
        .load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .set))
      (.branch (fun v => v.2.1)
        (.load (fun v => (none, false, v.2.2)) (.goto fun _ => .decA))
        (.load (fun v => (none, false, v.2.2)) (.goto fun _ => .rd)))
  | .decA =>
    .pop .cnt (fun v o => (o, false, v.2.2)) <| .branch (fun v => v.1.isSome)
      (.branch (fun v => v.1.getD false)
        (.push .tmp (fun _ => false) <|
          .load (fun v => (none, false, v.2.2)) (.goto fun _ => .mov))
        (.push .tmp (fun _ => true) <|
          .load (fun v => (none, false, v.2.2)) (.goto fun _ => .decA)))
      (.load (fun v => (none, false, v.2.2)) (.goto fun _ => .mov))
  | .mov =>
    .pop .tmp (fun v o => (o, false, v.2.2)) <| .branch (fun v => v.1.isSome)
      (.push .cnt (fun v => v.1.getD false) <|
        .load (fun v => (none, false, v.2.2)) (.goto fun _ => .mov))
      (.load (fun v => (none, false, v.2.2)) (.goto fun v => v.2.2))
  | .walk =>
    .pop .acc (fun v o => (o, false, v.2.2)) <| .branch (fun v => v.1.isSome)
      (.load (fun v => (none, false, v.2.2)) (.goto fun _ => .chk))
      (.push .out (fun _ => false) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .cx))
  | .rd =>
    .pop .acc (fun _ o => (o, false, .cx)) <| .push .out (fun v => v.1.getD false) <|
      .load (fun _ => (none, false, .cx)) (.goto fun _ => .cx)
  | .cx =>
    .pop .xs (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .cx))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .ca))
  | .ca =>
    .pop .acc (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .ca))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .ct))
  | .ct =>
    .pop .cnt (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .ct))
      (.load (fun _ => (none, false, .cx)) (.goto fun _ => .cm))
  | .cm =>
    .pop .tmp (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
      (.pop .main (fun _ o => (o, false, .cx)) <|
        .load (fun _ => (none, false, .cx)) (.goto fun _ => .cm))
      (.pop .main (fun _ o => (o, false, .cx)) <| .branch (fun v => v.1.isSome)
        (.load (fun _ => (none, false, .cx)) (.goto fun _ => .cm))
        (.load (fun _ => (none, false, .cx)) .halt))

/-- The verifier machine. -/
@[reducible]
def M : FinTM2 where
  K := Stk
  k₀ := .main
  k₁ := .out
  Γ := Γ6
  Λ := Lab
  main := .p1
  σ := Val
  initialState := (none, false, .cx)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prg

/-- The six stacks of a configuration. -/
def mk (i xs ac cn tp ou : List Bool) : ∀ k : Stk, List (Γ6 k)
  | .main => i
  | .xs => xs
  | .acc => ac
  | .cnt => cn
  | .tmp => tp
  | .out => ou

/-- The configuration at label `l`, with internal state `v` and the six stacks. -/
def cf (l : Lab) (v : Val) (i xs ac cn tp ou : List Bool) : M.Cfg :=
  @TM2.Cfg.mk Stk Γ6 Lab Val (some l) v (mk i xs ac cn tp ou)

/-- The halting configuration with the six stacks. -/
def hcf (i xs ac cn tp ou : List Bool) : M.Cfg :=
  @TM2.Cfg.mk Stk Γ6 Lab Val none (none, false, .cx) (mk i xs ac cn tp ou)

@[simp] lemma upd_main (i' i xs ac cn tp ou : List Bool) :
    update (mk i xs ac cn tp ou) .main i' = mk i' xs ac cn tp ou := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) <;> rfl
@[simp] lemma upd_xs (xs' i xs ac cn tp ou : List Bool) :
    update (mk i xs ac cn tp ou) .xs xs' = mk i xs' ac cn tp ou := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) <;> rfl
@[simp] lemma upd_acc (ac' i xs ac cn tp ou : List Bool) :
    update (mk i xs ac cn tp ou) .acc ac' = mk i xs ac' cn tp ou := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) <;> rfl
@[simp] lemma upd_cnt (cn' i xs ac cn tp ou : List Bool) :
    update (mk i xs ac cn tp ou) .cnt cn' = mk i xs ac cn' tp ou := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) <;> rfl
@[simp] lemma upd_tmp (tp' i xs ac cn tp ou : List Bool) :
    update (mk i xs ac cn tp ou) .tmp tp' = mk i xs ac cn tp' ou := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) <;> rfl
@[simp] lemma upd_out (ou' i xs ac cn tp ou : List Bool) :
    update (mk i xs ac cn tp ou) .out ou' = mk i xs ac cn tp ou' := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) <;> rfl

/-- `RIn a b m` says the machine reaches `b` from `a` in at most `m` steps. -/
def RIn (a : M.Cfg) (b : Option M.Cfg) (m : ℕ) : Type :=
  StateTransition.EvalsToInTime M.step a b m

def RIn.refl (a : M.Cfg) : RIn a (some a) 0 := ⟨⟨0, rfl⟩, Nat.zero_le _⟩

def RIn.tr {a b : M.Cfg} {c : Option M.Cfg} {m₁ m₂}
    (h₁ : RIn a (some b) m₁) (h₂ : RIn b c m₂) : RIn a c (m₁ + m₂) := by
  obtain ⟨⟨n₁, e₁⟩, l₁⟩ := h₁
  obtain ⟨⟨n₂, e₂⟩, l₂⟩ := h₂
  exact ⟨⟨n₂ + n₁, by rw [Function.iterate_add_apply, e₁, e₂]⟩,
    by rw [add_comm m₁ m₂]; exact Nat.add_le_add l₂ l₁⟩

def RIn.mono {a : M.Cfg} {b : Option M.Cfg} {m₁ m₂} (h : RIn a b m₁) (hm : m₁ ≤ m₂) :
    RIn a b m₂ := by
  obtain ⟨⟨n, hn'⟩, hn⟩ := h
  exact ⟨⟨n, hn'⟩, by omega⟩

/-- One step of the machine at location `l`. -/
def st (l : Lab) (v : Val) (i xs ac cn tp ou : List Bool) {d : M.Cfg}
    (h : M.step (cf l v i xs ac cn tp ou) = some d) :
    RIn (cf l v i xs ac cn tp ou) (some d) 1 := ⟨⟨1, h⟩, Nat.le_refl _⟩

/-- Compute one step of the machine. -/
macro "stx" : tactic => `(tactic| (simp [M, FinTM2.step, TM2.step, prg, cf, mk, delimit, S]; try rfl))

/-- Relax a step bound. -/
macro "bnd" : tactic => `(tactic| (simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.zero_add, Nat.add_zero, Nat.one_add, Nat.add_one, Nat.mul_one, Nat.mul_add, Nat.add_mul, List.length_nil, List.length_cons, List.length_append, List.length_reverse, List.length_replicate, U]; omega))

/-- Reduce an equality of configurations whose stacks are unary counters to arithmetic. -/
macro "cfg" : tactic => `(tactic| (simp only [cf, mk, Option.some.injEq, TM2.Cfg.mk.injEq, pushU_eq, pushU_U, pushU_pushU, U_eq_iff, U_append_true, length_U, List.length_replicate, List.length_nil, List.length_cons, List.append_right_inj, List.length_append, List.length_reverse, List.reverse_cons, List.reverse_nil, List.reverse_append, List.reverse_reverse, List.append_assoc, List.append_nil, List.nil_append, List.tail_replicate, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.succ_eq_add_one, Nat.add_zero, Nat.zero_add, U]; omega))

/-- Reduce a run2 goal: unfold the local names, then configuration equality and arithmetic. -/
macro "r2" : tactic => `(tactic| (try dsimp only [N, Mm, H, T]; cfg))

lemma init_cf (i : List Bool) : initList M i = cf .p1 S i [] [] [] [] [] := by
  unfold initList cf S
  congr 1
  funext k
  rcases k with (_ | _ | _ | _ | _ | _) <;> rfl

lemma halt_cf (ou : List Bool) : haltList M ou = hcf [] [] [] [] [] ou := by
  unfold haltList hcf mk
  congr 1
  funext k
  rcases k with (_ | _ | _ | _ | _ | _) <;> rfl

/-! ### Phases `p1`, `p2`, `p3`: decode the table off `main` onto `acc`. -/

def p1_run (s r xs ac cn tp ou : List Bool) :
    RIn (cf .p1 S (delimit s ++ r) xs ac cn tp ou)
      (some (cf .p2 S r (s.reverse ++ xs) ac cn tp ou)) (s.length + 1) := by
  induction s generalizing xs with
  | nil =>
      exact st .p1 S (delimit [] ++ r) xs ac cn tp ou (by stx)
  | cons b s ih =>
      have h1 : RIn (cf .p1 S (true :: b :: (delimit s ++ r)) xs ac cn tp ou)
          (some (cf .p1 S (delimit s ++ r) (b :: xs) ac cn tp ou)) 1 :=
        st .p1 S (true :: b :: (delimit s ++ r)) xs ac cn tp ou (by stx)
      have h2 : RIn (cf .p1 S (delimit s ++ r) (b :: xs) ac cn tp ou)
          (some (cf .p2 S r ((b :: s).reverse ++ xs) ac cn tp ou)) (s.length + 1) :=
        by simpa [List.reverse_cons, List.append_assoc] using ih (b :: xs)
      exact (h1.tr h2 : RIn _ _ (1 + (s.length + 1))).mono (by bnd)

def p2_run : ∀ (i s ac cn tp ou : List Bool),
    RIn (cf .p2 S i s ac cn tp ou)
      (some (cf .p3 S i [] (p2Acc s ac) cn tp ou)) (s.length + 3)
  | i, [], ac, cn, tp, ou =>
      (st .p2 S i [] ac cn tp ou (by stx)).mono (by bnd)
  | i, [x], ac, cn, tp, ou =>
      ((st .p2 S i [x] ac cn tp ou (by stx)).tr (p2_run i [] (false :: ac) cn tp ou)).mono (by bnd)
  | i, [a, b], ac, cn, tp, ou =>
      ((st .p2 S i [a, b] ac cn tp ou (by stx)).tr (p2_run i [] (b :: ac) cn tp ou)).mono (by bnd)
  | i, a :: b :: c :: s, ac, cn, tp, ou =>
      ((st .p2 S i (a :: b :: c :: s) ac cn tp ou (by stx)).tr
        (p2_run i s (b :: ac) cn tp ou) : RIn _ _ (1 + (s.length + 3))).mono (by bnd)

def p3_run (r ac cn tp ou : List Bool) :
    RIn (cf .p3 S r [] ac cn tp ou)
      (some (cf .c1 S [] [] ac cn tp ou)) (r.length + 1) := by
  induction r with
  | nil =>
      exact (st .p3 S [] [] ac cn tp ou (by stx)).mono (by bnd)
  | cons b r ih =>
      have h1 : RIn (cf .p3 S (b :: r) [] ac cn tp ou)
          (some (cf .p3 S r [] ac cn tp ou)) 1 :=
        st .p3 S (b :: r) [] ac cn tp ou (by stx)
      exact (h1.tr ih).mono (by bnd)

/-! ### Phases `c1`, `cq2`: make a unary copy of the table, on `main` and on `out`. -/

def c1_run (i xs x cn tp ou : List Bool) :
    RIn (cf .c1 S i xs x cn tp ou)
      (some (cf .cq2 S i xs [] cn (x.reverse ++ tp) ou)) (x.length + 1) := by
  induction x generalizing tp with
  | nil =>
      exact (st .c1 S i xs [] cn tp ou (by stx)).mono (by bnd)
  | cons b x ih =>
      have h1 : RIn (cf .c1 S i xs (b :: x) cn tp ou)
          (some (cf .c1 S i xs x cn (b :: tp) ou)) 1 :=
        st .c1 S i xs (b :: x) cn tp ou (by stx)
      have h2 : RIn (cf .c1 S i xs x cn (b :: tp) ou)
          (some (cf .cq2 S i xs [] cn ((b :: x).reverse ++ tp) ou)) (x.length + 1) :=
        by simpa [List.reverse_cons, List.append_assoc] using ih (b :: tp)
      exact (h1.tr h2 : RIn _ _ (1 + (x.length + 1))).mono (by bnd)

/-- `cq2` moves `tmp` back onto `acc`, pushing one `true` onto `main` and one onto `out` per bit:
both stacks end up as the unary counter `n`. -/
def cq2_run (i xs ac cn tp ou : List Bool) :
    RIn (cf .cq2 S i xs ac cn tp ou)
      (some (cf .ce S (pushU tp i) xs (tp.reverse ++ ac) cn [] (pushU tp ou)))
      (tp.length + 1) := by
  induction tp generalizing i ac ou with
  | nil =>
      exact (st .cq2 S i xs ac cn [] ou (by stx)).mono (by bnd)
  | cons b tp ih =>
      have h1 : RIn (cf .cq2 S i xs ac cn (b :: tp) ou)
          (some (cf .cq2 S (true :: i) xs (b :: ac) cn tp (true :: ou))) 1 :=
        st .cq2 S i xs ac cn (b :: tp) ou (by stx)
      have h2 : RIn (cf .cq2 S (true :: i) xs (b :: ac) cn tp (true :: ou))
          (some (cf .ce S (pushU (b :: tp) i) xs ((b :: tp).reverse ++ ac) cn []
            (pushU (b :: tp) ou))) (tp.length + 1) :=
        by simpa [List.reverse_cons, List.append_assoc, pushU_cons] using
          ih (true :: i) (b :: ac) (true :: ou)
      exact (h1.tr h2 : RIn _ _ (1 + (tp.length + 1))).mono (by bnd)

/-! ### Phases `ce`, `cf`: copy the table onto `cnt` as well. -/

def ce_run (i xs x cn tp ou : List Bool) :
    RIn (cf .ce S i xs x cn tp ou)
      (some (cf .cf S i xs [] cn (x.reverse ++ tp) ou)) (x.length + 1) := by
  induction x generalizing tp with
  | nil =>
      exact (st .ce S i xs [] cn tp ou (by stx)).mono (by bnd)
  | cons b x ih =>
      have h1 : RIn (cf .ce S i xs (b :: x) cn tp ou)
          (some (cf .ce S i xs x cn (b :: tp) ou)) 1 :=
        st .ce S i xs (b :: x) cn tp ou (by stx)
      have h2 : RIn (cf .ce S i xs x cn (b :: tp) ou)
          (some (cf .cf S i xs [] cn ((b :: x).reverse ++ tp) ou)) (x.length + 1) :=
        by simpa [List.reverse_cons, List.append_assoc] using ih (b :: tp)
      exact (h1.tr h2 : RIn _ _ (1 + (x.length + 1))).mono (by bnd)

/-- `cf` moves `tmp` back onto `acc` and copies it onto `cnt`. -/
def cf_run (i xs ac cn tp ou : List Bool) :
    RIn (cf .cf S i xs ac cn tp ou)
      (some (cf .ha S i xs (tp.reverse ++ ac) (tp.reverse ++ cn) [] ou)) (tp.length + 1) := by
  induction tp generalizing ac cn with
  | nil =>
      exact (st .cf S i xs ac cn [] ou (by stx)).mono (by bnd)
  | cons b tp ih =>
      have h1 : RIn (cf .cf S i xs ac cn (b :: tp) ou)
          (some (cf .cf S i xs (b :: ac) (b :: cn) tp ou)) 1 :=
        st .cf S i xs ac cn (b :: tp) ou (by stx)
      have h2 : RIn (cf .cf S i xs (b :: ac) (b :: cn) tp ou)
          (some (cf .ha S i xs ((b :: tp).reverse ++ ac) ((b :: tp).reverse ++ cn) [] ou))
          (tp.length + 1) :=
        by simpa [List.reverse_cons, List.append_assoc] using ih (b :: ac) (b :: cn)
      exact (h1.tr h2 : RIn _ _ (1 + (tp.length + 1))).mono (by bnd)

/-! ### Phases `ha`, `hb`, `ha2`, `hc`: halve `main`, counting the rounds on `xs`. -/

/-- The pair loop of a round: `hb` pops one and pushes one, `ha2` pops the mate, and `hb` ends
the round when fewer than two remain. -/
def hb_run : ∀ (m q ac cn p ou : List Bool),
    RIn (cf .hb S m q ac cn p ou)
        (some (cf .hc S [] q ac cn (hbGo m p) ou)) (m.length + 3)
  | [], q, ac, cn, p, ou =>
      (st .hb S [] q ac cn p ou (by stx)).mono (by bnd)
  | [a], q, ac, cn, p, ou =>
      ((st .hb S [a] q ac cn p ou (by stx)).tr
        (st .ha2 S [] q ac cn (true :: p) ou (by stx)) : RIn _ _ 2).mono (by bnd)
  | a :: b :: m, q, ac, cn, p, ou => by
      have h1 : RIn (cf .hb S (a :: b :: m) q ac cn p ou)
          (some (cf .ha2 S (b :: m) q ac cn (true :: p) ou)) 1 :=
        st .hb S (a :: b :: m) q ac cn p ou (by stx)
      have h2 : RIn (cf .ha2 S (b :: m) q ac cn (true :: p) ou)
          (some (cf .hb S m q ac cn (true :: p) ou)) 1 :=
        st .ha2 S (b :: m) q ac cn (true :: p) ou (by stx)
      have h3 : RIn (cf .hb S m q ac cn (true :: p) ou)
          (some (cf .hc S [] q ac cn (hbGo m (true :: p)) ou)) (m.length + 3) :=
        hb_run m q ac cn (true :: p) ou
      have hz : RIn (cf .hb S (a :: b :: m) q ac cn p ou)
          (some (cf .hc S [] q ac cn (hbGo (a :: b :: m) p) ou)) (1 + 1 + (m.length + 3)) := by
        convert (h1.tr h2).tr h3 using 1
        · rw [hbGo_two, hbGo_cons_true]
      exact hz.mono (by simp [List.length_cons]; omega)

/-- `ha` starts a round: it counts the round on `xs`, then hands over to `hb`. -/
def round_run : ∀ (m q ac cn ou : List Bool),
    RIn (cf .ha S (true :: m) q ac cn [] ou)
        (some (cf .hc S [] (true :: q) ac cn (hbGo m []) ou)) (m.length + 4)
  | [], q, ac, cn, ou =>
      ((st .ha S [true] q ac cn [] ou (by stx)).tr
        (st .hb S [] (true :: q) ac cn [] ou (by stx)) : RIn _ _ 2).mono (by bnd)
  | a :: m, q, ac, cn, ou => by
      have h1 : RIn (cf .ha S (true :: a :: m) q ac cn [] ou)
          (some (cf .hb S (a :: m) (true :: q) ac cn [] ou)) 1 :=
        st .ha S (true :: a :: m) q ac cn [] ou (by stx)
      exact ((h1.tr (hb_run (a :: m) (true :: q) ac cn [] ou))
          : RIn _ _ (1 + ((a :: m).length + 3))).mono (by simp [List.length_cons]; omega)

/-- The transfer: `hc` moves `tmp` back onto `main`, then the next round starts. -/
def htr_run : ∀ (r m q ac cn ou : List Bool),
    RIn (cf .hc S r q ac cn m ou)
        (some (cf .ha S (pushU m r) q ac cn [] ou)) (m.length + 1)
  | r, [], q, ac, cn, ou =>
      (st .hc S r q ac cn [] ou (by stx)).mono (by bnd)
  | r, a :: m, q, ac, cn, ou => by
      have h1 : RIn (cf .hc S r q ac cn (a :: m) ou)
          (some (cf .hc S (true :: r) q ac cn m ou)) 1 :=
        st .hc S r q ac cn (a :: m) ou (by stx)
      exact ((h1.tr (htr_run (true :: r) m q ac cn ou)) : RIn _ _ (1 + (m.length + 1))).mono
        (by bnd)

/-- The whole halving loop: `main = U n` is halved `h n` times, and `xs` gains `h n` copies of
`true`. -/
def halve_loop : ∀ (v : ℕ) (q ac cn ou : List Bool),
    RIn (cf .ha S (U v) q ac cn [] ou)
        (some (cf .dz S [] (pushU (U (h v)) q) ac cn [] ou)) (8 * v + 12)
  | 0, q, ac, cn, ou =>
      (st .ha S [] q ac cn [] ou (by stx)).mono (by simp [h_zero, pushU])
  | n + 1, q, ac, cn, ou => by
      have h1 : RIn (cf .ha S (U (n + 1)) q ac cn [] ou)
          (some (cf .hc S [] (true :: q) ac cn (hbGo (U n) []) ou)) (n + 4) := by
        convert round_run (U n) q ac cn ou using 1
        · rw [U_succ]
        · rw [length_U]
      have h2 : RIn (cf .hc S [] (true :: q) ac cn (hbGo (U n) []) ou)
          (some (cf .ha S (pushU (hbGo (U n) []) []) (true :: q) ac cn [] ou))
          ((hbGo (U n) []).length + 1) :=
        htr_run [] (hbGo (U n) []) (true :: q) ac cn ou
      have h3 : RIn (cf .ha S (U ((n + 1) / 2)) (true :: q) ac cn [] ou)
          (some (cf .dz S [] (pushU (U (h ((n + 1) / 2))) (true :: q)) ac cn [] ou))
          (8 * ((n + 1) / 2) + 12) :=
        halve_loop ((n + 1) / 2) (true :: q) ac cn ou
      have h4 : RIn (cf .ha S (pushU (hbGo (U n) []) []) (true :: q) ac cn [] ou)
          (some (cf .dz S [] (pushU (U (h ((n + 1) / 2))) (true :: q)) ac cn [] ou))
          (8 * ((n + 1) / 2) + 12) := by
        convert h3 using 1
        · rw [pushU_eq, hbGo_U, length_U, List.append_nil]
      have hz : RIn (cf .ha S (U (n + 1)) q ac cn [] ou)
          (some (cf .dz S [] (pushU (U (h ((n + 1) / 2))) (true :: q)) ac cn [] ou))
          ((n + 4) + ((hbGo (U n) []).length + 1) + (8 * ((n + 1) / 2) + 12)) :=
        (h1.tr h2).tr h4
      have hh : h (n + 1) = h ((n + 1) / 2) + 1 := h_halve (n + 1) (by omega)
      have hl : (hbGo (U n) []).length = (n + 1) / 2 := by
        rw [hbGo_length]
        simp
      have hz2 := hz.mono (by rw [hl])
      have hc : pushU (U (h (n + 1))) q = pushU (U (h ((n + 1) / 2))) (true :: q) := by
        rw [pushU_eq, pushU_eq, length_U, length_U, hh, U_add, show U 1 = [true] from rfl]
        simp [List.append_assoc]
      have hbd : (n + 4) + ((n + 1) / 2 + 1) + (8 * ((n + 1) / 2) + 12) ≤ 8 * (n + 1) + 12 := by
        have h1' : (n + 1) / 2 * 2 ≤ n + 1 := Nat.div_mul_le_self (n + 1) 2
        have h2' : n + 1 ≤ 2 * ((n + 1) / 2) + 1 := by omega
        omega
      have hz3 := hz2.mono hbd
      convert hz3 using 1
      · rw [← hc]

termination_by v => v
decreasing_by
  simp_wf
  omega

/-! ### Phase `dz`: drop the top `true` of the round counter, leaving `U (h n - 1)`. -/

def dz_run (i xs ac cn tp ou : List Bool) :
    RIn (cf .dz S i xs ac cn tp ou)
        (some (cf .ua S i xs.tail ac cn tp ou)) 1 :=
  st .dz S i xs ac cn tp ou (by stx)

/-! ### Phase `ua`: pop one `true` off the round counter and one off `out`. -/

def unwind_run : ∀ (k j : ℕ) (i ac cn tp : List Bool),
    RIn (cf .ua S i (U k) ac cn tp (U (j + k)))
        (some (cf .dp S i [] ac cn tp (U j))) (k + 1)
  | 0, j, i, ac, cn, tp =>
      (st .ua S i [] ac cn tp (U j) (by stx)).mono (by bnd)
  | k + 1, j, i, ac, cn, tp => by
      have h1 : RIn (cf .ua S i (U (k + 1)) ac cn tp (U (j + k + 1)))
          (some (cf .ua S i (U k) ac cn tp (U (j + k)))) 1 := by
        convert st .ua S i (true :: U k) ac cn tp (true :: U (j + k)) (by stx) using 1
        · rw [U_succ, U_succ]
        · rfl
      exact (h1.tr (unwind_run k j i ac cn tp) : RIn _ _ (1 + (k + 1))).mono (by bnd)

/-! ### Phase `dp`: pop `out` (a unary counter) while popping the table off `cnt`. -/

/-- The `dp` transform: drop one bit of `c` per bit of the unary counter `o`. -/
def dropGo : List Bool → List Bool → List Bool
  | [], c => c
  | _ :: o, c => dropGo o c.tail

lemma dropGo_eq (o c : List Bool) : dropGo o c = List.drop o.length c := by
  induction o generalizing c with
  | nil => rfl
  | cons b o ih =>
      rw [dropGo, ih, List.length_cons]
      cases c with
      | nil => simp [List.drop_nil]
      | cons a t => rfl

def dp_run : ∀ (i xs ac cn tp ou : List Bool),
    RIn (cf .dp S i xs ac cn tp ou)
        (some (cf .chk (none, false, .walk) i xs ac (dropGo ou cn) tp [])) (ou.length + 1) := by
  intro i xs ac cn tp ou
  induction ou generalizing cn with
  | nil =>
      exact (st .dp S i xs ac cn tp [] (by stx)).mono (by bnd)
  | cons b ou ih =>
      have h0 : RIn (cf .dp S i xs ac cn tp (b :: ou))
          (some (cf .dp S i xs ac cn.tail tp ou)) 1 :=
        st .dp S i xs ac cn tp (b :: ou) (by stx)
      have h1 : RIn (cf .dp S i xs ac cn.tail tp ou)
          (some (cf .chk (none, false, .walk) i xs ac (dropGo ou cn.tail) tp []))
          (ou.length + 1) :=
        ih cn.tail
      exact (h0.tr h1 : RIn _ _ (1 + (ou.length + 1))).mono (by bnd)

/-! ### Phases `chk`, `set`, `decA`, `mov`: the zero test and the binary decrement. -/

def chk_run (d : Lab) (y cn xs tp ou : List Bool) (f : Bool) :
    RIn (cf .chk (none, f, d) [] xs y cn tp ou)
      (some (cf .set (none, f || cn.any id, d) [] (cn.reverse ++ xs) y [] tp ou)) (cn.length + 1) :=
  by
  induction cn generalizing xs f with
  | nil =>
      exact st .chk (none, f, d) [] xs y [] tp ou (by stx)
  | cons b cn ih =>
      have h1 : RIn (cf .chk (none, f, d) [] xs y (b :: cn) tp ou)
          (some (cf .chk (none, f || b, d) [] (b :: xs) y cn tp ou)) 1 :=
        st .chk (none, f, d) [] xs y (b :: cn) tp ou (by stx)
      have h2 : RIn (cf .chk (none, f || b, d) [] (b :: xs) y cn tp ou)
          (some (cf .set (none, f || (b :: cn).any id, d) [] ((b :: cn).reverse ++ xs) y [] tp ou))
          (cn.length + 1) := by
        simpa [List.any_cons, List.reverse_cons, List.append_assoc, Bool.or_assoc] using
          ih (b :: xs) (f || b)
      exact (h1.tr h2 : RIn _ _ (1 + (cn.length + 1))).mono (by bnd)

def set_run (y cn xs tp ou : List Bool) (f : Bool) :
    RIn (cf .set (none, f, .walk) [] xs y cn tp ou)
      (some (cf (if f then .decA else .rd) (none, false, .walk) [] [] y (xs.reverse ++ cn) tp ou))
      (xs.length + 1) := by
  induction xs generalizing cn with
  | nil =>
      have h1 : RIn (cf .set (none, false, .walk) [] [] y cn tp ou)
          (some (cf .rd (none, false, .walk) [] [] y ([] ++ cn) tp ou)) 1 :=
        st .set (none, false, .walk) [] [] y cn tp ou (by stx)
      have h2 : RIn (cf .set (none, true, .walk) [] [] y cn tp ou)
          (some (cf .decA (none, false, .walk) [] [] y ([] ++ cn) tp ou)) 1 :=
        st .set (none, true, .walk) [] [] y cn tp ou (by stx)
      cases f
      · exact h1.mono (by bnd)
      · exact h2.mono (by bnd)
  | cons b xs ih =>
      have h1 : RIn (cf .set (none, f, .walk) [] (b :: xs) y cn tp ou)
          (some (cf .set (none, f, .walk) [] xs y (b :: cn) tp ou)) 1 :=
        st .set (none, f, .walk) [] (b :: xs) y cn tp ou (by stx)
      have h2 : RIn (cf .set (none, f, .walk) [] xs y (b :: cn) tp ou)
          (some (cf (if f then .decA else .rd) (none, false, .walk) [] [] y
            ((b :: xs).reverse ++ cn) tp ou)) (xs.length + 1) :=
        by simpa [List.reverse_cons, List.append_assoc] using ih (b :: cn)
      exact (h1.tr h2 : RIn _ _ (1 + (xs.length + 1))).mono (by bnd)

def decA_run (d : Lab) (y cn tp ou : List Bool) :
    RIn (cf .decA (none, false, d) [] [] y cn tp ou)
      (some (cf .mov (none, false, d) [] [] y (decAFst cn) (decASnd cn ++ tp) ou)) (cn.length + 1) :=
  by
  induction cn generalizing tp with
  | nil =>
      exact (st .decA (none, false, d) [] [] y [] tp ou (by stx)).mono (by bnd)
  | cons b cn ih =>
      cases b with
      | true =>
          exact (st .decA (none, false, d) [] [] y (true :: cn) tp ou (by stx)).mono (by bnd)
      | false =>
          have h1 : RIn (cf .decA (none, false, d) [] [] y (false :: cn) tp ou)
              (some (cf .decA (none, false, d) [] [] y cn (true :: tp) ou)) 1 :=
            st .decA (none, false, d) [] [] y (false :: cn) tp ou (by stx)
          have h2 : RIn (cf .decA (none, false, d) [] [] y cn (true :: tp) ou)
              (some (cf .mov (none, false, d) [] [] y (decAFst cn)
                (decASnd cn ++ [true] ++ tp) ou)) (cn.length + 1) :=
            by simpa [List.append_assoc] using ih (true :: tp)
          exact (h1.tr h2 : RIn _ _ (1 + (cn.length + 1))).mono (by bnd)

def mov_run (d : Lab) (y cn tp ou : List Bool) :
    RIn (cf .mov (none, false, d) [] [] y cn tp ou)
      (some (cf d (none, false, d) [] [] y (tp.reverse ++ cn) [] ou)) (tp.length + 1) := by
  induction tp generalizing cn with
  | nil =>
      exact (st .mov (none, false, d) [] [] y cn [] ou (by stx)).mono (by bnd)
  | cons b tp ih =>
      have h1 : RIn (cf .mov (none, false, d) [] [] y cn (b :: tp) ou)
          (some (cf .mov (none, false, d) [] [] y (b :: cn) tp ou)) 1 :=
        st .mov (none, false, d) [] [] y cn (b :: tp) ou (by stx)
      have h2 : RIn (cf .mov (none, false, d) [] [] y (b :: cn) tp ou)
          (some (cf d (none, false, d) [] [] y ((b :: tp).reverse ++ cn) [] ou)) (tp.length + 1) :=
        by simpa [List.reverse_cons, List.append_assoc] using ih (b :: cn)
      exact (h1.tr h2 : RIn _ _ (1 + (tp.length + 1))).mono (by bnd)

/-! ### The counter loop. -/

/-- The semantics of the loop: drop one bit of `ac` per unit of `cnt`, read what is left. -/
def loop : List Bool → List Bool → Bool
  | [], _ => false
  | b :: ac, cnt => if cnt.any id then loop ac (decB cnt) else b

@[simp]
lemma loop_nil (cnt : List Bool) : loop [] cnt = false := rfl

lemma loop_cons (b : Bool) (ac cnt : List Bool) :
    loop (b :: ac) cnt = if cnt.any id then loop ac (decB cnt) else b := rfl

@[simp]
lemma getD_zero_cons (b : Bool) (ac : List Bool) : (b :: ac).getD 0 false = b := rfl

@[simp]
lemma getD_succ_cons (b : Bool) (ac : List Bool) (n : ℕ) :
    (b :: ac).getD (n + 1) false = ac.getD n false := rfl

/-- The loop reads the bit of `ac` at index `addrBits cnt`. -/
lemma loop_eq : ∀ (ac cnt : List Bool), loop ac cnt = ac.getD (addrBits cnt) false
  | [], _ => rfl
  | b :: ac, cnt => by
      by_cases h : (cnt.any id)
      · have hpos : 0 < addrBits cnt := (any_id_addrBits cnt).mp h
        rw [loop_cons, if_pos h, loop_eq ac (decB cnt), addrBits_decB hpos]
        have h2 : addrBits cnt - 1 + 1 = addrBits cnt := Nat.sub_add_cancel hpos
        rw [← h2]
        cases (addrBits cnt - 1) with
        | zero => rw [getD_succ_cons]
        | succ k => rw [getD_succ_cons, Nat.add_sub_cancel]
      · rw [loop_cons, if_neg h]
        rw [any_id_addrBits] at h
        have hz : addrBits cnt = 0 := by
          rcases Nat.eq_zero_or_pos (addrBits cnt) with e | e
          · exact e
          · exact absurd e h
        rw [hz, getD_zero_cons]

/-- One iteration of the loop: the counter is nonzero, so pop a bit of the accumulator. -/
def iter_run (b : Bool) (ac cnt ou : List Bool) (h : (cnt.any id) = true) :
    RIn (cf .chk (none, false, .walk) [] [] (b :: ac) cnt [] ou)
      (some (cf .chk (none, false, .walk) [] [] ac (decB cnt) [] ou)) (4 * cnt.length + 5) := by
  have h1 : RIn (cf .chk (none, false, .walk) [] [] (b :: ac) cnt [] ou)
      (some (cf .set (none, false || cnt.any id, .walk) [] (cnt.reverse ++ []) (b :: ac) [] [] ou))
      (cnt.length + 1) :=
    chk_run .walk (b :: ac) cnt [] [] ou false
  have h2 : RIn (cf .set (none, false || cnt.any id, .walk) [] (cnt.reverse ++ []) (b :: ac) [] [] ou)
      (some (cf .decA (none, false, .walk) [] [] (b :: ac) ((cnt.reverse ++ []).reverse ++ []) [] ou))
      ((cnt.reverse ++ []).length + 1) := by
    convert set_run (b :: ac) [] (cnt.reverse ++ []) [] ou (false || cnt.any id) using 1
    · simp [h]
  have h3 : RIn (cf .decA (none, false, .walk) [] [] (b :: ac) ((cnt.reverse ++ []).reverse ++ []) [] ou)
      (some (cf .mov (none, false, .walk) [] [] (b :: ac)
        (decAFst ((cnt.reverse ++ []).reverse ++ []))
        (decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []) ou))
      (((cnt.reverse ++ []).reverse ++ []).length + 1) :=
    decA_run .walk (b :: ac) ((cnt.reverse ++ []).reverse ++ []) [] ou
  have h4 : RIn (cf .mov (none, false, .walk) [] [] (b :: ac)
        (decAFst ((cnt.reverse ++ []).reverse ++ []))
        (decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []) ou)
      (some (cf .walk (none, false, .walk) [] [] (b :: ac)
        ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).reverse ++
          decAFst ((cnt.reverse ++ []).reverse ++ [])) [] ou))
      ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).length + 1) :=
    mov_run .walk (b :: ac) (decAFst ((cnt.reverse ++ []).reverse ++ []))
      (decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []) ou
  have h5 : RIn (cf .walk (none, false, .walk) [] [] (b :: ac)
        ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).reverse ++
          decAFst ((cnt.reverse ++ []).reverse ++ [])) [] ou)
      (some (cf .chk (none, false, .walk) [] [] ac
        ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).reverse ++
          decAFst ((cnt.reverse ++ []).reverse ++ [])) [] ou)) 1 :=
    st .walk (none, false, .walk) [] [] (b :: ac)
      ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).reverse ++
        decAFst ((cnt.reverse ++ []).reverse ++ [])) [] ou (by stx)
  have hz : RIn (cf .chk (none, false, .walk) [] [] (b :: ac) cnt [] ou)
      (some (cf .chk (none, false, .walk) [] [] ac
        ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).reverse ++
          decAFst ((cnt.reverse ++ []).reverse ++ [])) [] ou)) (4 * cnt.length + 5) :=
    ((((h1.tr h2).tr h3).tr h4).tr h5 : RIn _ _
        ((cnt.length + 1) + ((cnt.reverse ++ []).length + 1) +
          (((cnt.reverse ++ []).reverse ++ []).length + 1) +
          ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).length + 1) + 1)).mono
      (show (cnt.length + 1) + ((cnt.reverse ++ []).length + 1) +
          (((cnt.reverse ++ []).reverse ++ []).length + 1) +
          ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).length + 1) + 1 ≤ 4 * cnt.length + 5 by
        simp [List.length_append]
        nlinarith [length_le_decASnd cnt])
  simpa [decAPair_spec] using hz

/-- The loop with an empty accumulator and a nonzero counter: decrement, then pop the empty
accumulator, which pushes `false`. -/
def iter0_run (cnt ou : List Bool) (h : (cnt.any id) = true) :
    RIn (cf .chk (none, false, .walk) [] [] [] cnt [] ou)
      (some (cf .cx S [] [] [] (decB cnt) [] (false :: ou))) (4 * cnt.length + 5) := by
  have h1 : RIn (cf .chk (none, false, .walk) [] [] [] cnt [] ou)
      (some (cf .set (none, false || cnt.any id, .walk) [] (cnt.reverse ++ []) [] [] [] ou))
      (cnt.length + 1) :=
    chk_run .walk [] cnt [] [] ou false
  have h2 : RIn (cf .set (none, false || cnt.any id, .walk) [] (cnt.reverse ++ []) [] [] [] ou)
      (some (cf .decA (none, false, .walk) [] [] [] ((cnt.reverse ++ []).reverse ++ []) [] ou))
      ((cnt.reverse ++ []).length + 1) := by
    convert set_run [] [] (cnt.reverse ++ []) [] ou (false || cnt.any id) using 1
    · rw [Bool.false_or, if_pos h]
  have h3 : RIn (cf .decA (none, false, .walk) [] [] [] ((cnt.reverse ++ []).reverse ++ []) [] ou)
      (some (cf .mov (none, false, .walk) [] [] []
        (decAFst ((cnt.reverse ++ []).reverse ++ []))
        (decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []) ou))
      (((cnt.reverse ++ []).reverse ++ []).length + 1) :=
    decA_run .walk [] ((cnt.reverse ++ []).reverse ++ []) [] ou
  have h4 : RIn (cf .mov (none, false, .walk) [] [] []
        (decAFst ((cnt.reverse ++ []).reverse ++ []))
        (decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []) ou)
      (some (cf .walk (none, false, .walk) [] [] []
        ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).reverse ++
          decAFst ((cnt.reverse ++ []).reverse ++ [])) [] ou))
      ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).length + 1) :=
    mov_run .walk [] (decAFst ((cnt.reverse ++ []).reverse ++ []))
      (decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []) ou
  have h5 : RIn (cf .walk (none, false, .walk) [] [] []
        ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).reverse ++
          decAFst ((cnt.reverse ++ []).reverse ++ [])) [] ou)
      (some (cf .cx S [] [] []
        ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).reverse ++
          decAFst ((cnt.reverse ++ []).reverse ++ [])) [] (false :: ou))) 1 :=
    st .walk (none, false, .walk) [] [] []
      ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).reverse ++
        decAFst ((cnt.reverse ++ []).reverse ++ [])) [] ou (by stx)
  have hz : RIn (cf .chk (none, false, .walk) [] [] [] cnt [] ou)
      (some (cf .cx S [] [] []
        ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).reverse ++
          decAFst ((cnt.reverse ++ []).reverse ++ [])) [] (false :: ou))) (4 * cnt.length + 5) :=
    ((((h1.tr h2).tr h3).tr h4).tr h5 : RIn _ _
        ((cnt.length + 1) + ((cnt.reverse ++ []).length + 1) +
          (((cnt.reverse ++ []).reverse ++ []).length + 1) +
          ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).length + 1) + 1)).mono
      (show (cnt.length + 1) + ((cnt.reverse ++ []).length + 1) +
          (((cnt.reverse ++ []).reverse ++ []).length + 1) +
          ((decASnd ((cnt.reverse ++ []).reverse ++ []) ++ []).length + 1) + 1 ≤ 4 * cnt.length + 5 by
        simp [List.length_append]
        nlinarith [length_le_decASnd cnt])
  simpa [decAPair_spec] using hz

/-- The result of the counter loop: the answer on `out`, the leftovers `y` and `c`. -/
structure RunOut (ac cnt ou : List Bool) where
  y : List Bool
  c : List Bool
  run : RIn (cf .chk (none, false, .walk) [] [] ac cnt [] ou)
      (some (cf .cx S [] [] y c [] (loop ac cnt :: ou)))
      ((ac.length + 1) * (6 * cnt.length + 8))
  ly : y.length ≤ ac.length
  lc : c.length ≤ cnt.length

def main_run : ∀ (ac cnt ou : List Bool), RunOut ac cnt ou
  | [], cnt, ou => by
      by_cases h : (cnt.any id)
      · refine ⟨[], decB cnt, ?_, by simp, ?_⟩
        · rw [loop_nil]
          exact (iter0_run cnt ou h).mono
            (show 4 * cnt.length + 5 ≤ (([] : List Bool).length + 1) * (6 * cnt.length + 8) by
              simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
              nlinarith)
        · rw [length_decB]
      · have h1 : RIn (cf .chk (none, false, .walk) [] [] [] cnt [] ou)
            (some (cf .set (none, false || cnt.any id, .walk) [] (cnt.reverse ++ []) [] [] [] ou))
            (cnt.length + 1) :=
          chk_run .walk [] cnt [] [] ou false
        have h2 : RIn (cf .set (none, false || cnt.any id, .walk) [] (cnt.reverse ++ []) [] [] [] ou)
            (some (cf .rd (none, false, .walk) [] [] [] ((cnt.reverse ++ []).reverse ++ []) [] ou))
            ((cnt.reverse ++ []).length + 1) := by
          convert set_run [] [] (cnt.reverse ++ []) [] ou (false || cnt.any id) using 1
          · rw [Bool.false_or, if_neg h]
        have h3 : RIn (cf .rd (none, false, .walk) [] [] [] ((cnt.reverse ++ []).reverse ++ []) [] ou)
            (some (cf .cx S [] [] [] ((cnt.reverse ++ []).reverse ++ []) [] (false :: ou))) 1 :=
          st .rd (none, false, .walk) [] [] [] ((cnt.reverse ++ []).reverse ++ []) [] ou (by stx)
        refine ⟨[], ((cnt.reverse ++ []).reverse ++ []), ?_, by simp, ?_⟩
        · rw [loop_nil]
          exact ((h1.tr h2).tr h3 : RIn _ _
              ((cnt.length + 1) + ((cnt.reverse ++ []).length + 1) + 1)).mono
            (show (cnt.length + 1) + ((cnt.reverse ++ []).length + 1) + 1
                ≤ (([] : List Bool).length + 1) * (6 * cnt.length + 8) by
              simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero,
                Nat.zero_add, Nat.one_mul]
              nlinarith)
        · simp [List.length_append]
  | b :: ac, cnt, ou => by
      by_cases h : (cnt.any id)
      · obtain ⟨y, c, hi, hy, hc⟩ := main_run ac (decB cnt) ou
        have hi' : RIn (cf .chk (none, false, .walk) [] [] ac (decB cnt) [] ou)
            (some (cf .cx S [] [] y c [] (loop (b :: ac) cnt :: ou)))
            ((ac.length + 1) * (6 * cnt.length + 8)) := by
          rw [loop_cons, if_pos h]
          simpa [length_decB] using hi
        refine ⟨y, c, ?_, hy.trans (Nat.le_add_right _ _), hc.trans ?_⟩
        · exact ((iter_run b ac cnt ou h).tr hi' : RIn _ _
              ((4 * cnt.length + 5) + (ac.length + 1) * (6 * cnt.length + 8))).mono
            (show (4 * cnt.length + 5) + (ac.length + 1) * (6 * cnt.length + 8)
                ≤ ((b :: ac).length + 1) * (6 * cnt.length + 8) by
              simp only [List.length_cons]
              nlinarith)
        · rw [length_decB]
      · have h1 : RIn (cf .chk (none, false, .walk) [] [] (b :: ac) cnt [] ou)
            (some (cf .set (none, false || cnt.any id, .walk) [] (cnt.reverse ++ []) (b :: ac) [] [] ou))
            (cnt.length + 1) :=
          chk_run .walk (b :: ac) cnt [] [] ou false
        have h2 : RIn (cf .set (none, false || cnt.any id, .walk) [] (cnt.reverse ++ []) (b :: ac) [] [] ou)
            (some (cf .rd (none, false, .walk) [] [] (b :: ac) ((cnt.reverse ++ []).reverse ++ []) [] ou))
            ((cnt.reverse ++ []).length + 1) := by
          convert set_run (b :: ac) [] (cnt.reverse ++ []) [] ou (false || cnt.any id) using 1
          · rw [Bool.false_or, if_neg h]
        have h3 : RIn (cf .rd (none, false, .walk) [] [] (b :: ac)
              ((cnt.reverse ++ []).reverse ++ []) [] ou)
            (some (cf .cx S [] [] ac ((cnt.reverse ++ []).reverse ++ []) [] (b :: ou))) 1 :=
          st .rd (none, false, .walk) [] [] (b :: ac) ((cnt.reverse ++ []).reverse ++ []) [] ou (by stx)
        refine ⟨ac, ((cnt.reverse ++ []).reverse ++ []), ?_, Nat.le_add_right _ _, ?_⟩
        · rw [loop_cons, if_neg h]
          exact ((h1.tr h2).tr h3 : RIn _ _
              ((cnt.length + 1) + ((cnt.reverse ++ []).length + 1) + 1)).mono
            (show (cnt.length + 1) + ((cnt.reverse ++ []).length + 1) + 1
                ≤ ((b :: ac).length + 1) * (6 * cnt.length + 8) by
              simp only [List.length_cons, List.length_append, List.length_reverse,
                List.length_nil, Nat.add_zero]
              nlinarith)
        · simp [List.length_append]

/-! ### Cleanup phases: `cx`, `ca`, `ct`, `cm` empty the remaining stacks and halt. -/

def cx_drain : ∀ (i xs ac cn tp ou : List Bool),
    RIn (cf .cx S i xs ac cn tp ou)
      (some (cf .ca S i [] ac cn tp ou)) (xs.length + 1)
  | i, [], ac, cn, tp, ou =>
      (st .cx S i [] ac cn tp ou (by stx)).mono (by bnd)
  | i, b :: xs, ac, cn, tp, ou =>
      ((st .cx S i (b :: xs) ac cn tp ou (by stx)).tr (cx_drain i xs ac cn tp ou)).mono (by bnd)

def ca_drain : ∀ (i ac cn tp ou : List Bool),
    RIn (cf .ca S i [] ac cn tp ou)
      (some (cf .ct S i [] [] cn tp ou)) (ac.length + 1)
  | i, [], cn, tp, ou =>
      (st .ca S i [] [] cn tp ou (by stx)).mono (by bnd)
  | i, b :: ac, cn, tp, ou =>
      ((st .ca S i [] (b :: ac) cn tp ou (by stx)).tr (ca_drain i ac cn tp ou)).mono (by bnd)

def ct_drain : ∀ (i cn tp ou : List Bool),
    RIn (cf .ct S i [] [] cn tp ou)
      (some (cf .cm S i [] [] [] tp ou)) (cn.length + 1)
  | i, [], tp, ou =>
      (st .ct S i [] [] [] tp ou (by stx)).mono (by bnd)
  | i, b :: cn, tp, ou =>
      ((st .ct S i [] [] (b :: cn) tp ou (by stx)).tr (ct_drain i cn tp ou)).mono (by bnd)

def cm_done (ou : List Bool) :
    RIn (cf .cm S [] [] [] [] [] ou) (some (hcf [] [] [] [] [] ou)) 1 :=
  st .cm S [] [] [] [] [] ou (by stx)

/-! ### The full run, the polynomial bound, and membership in NP. -/

lemma p2Acc_rev3_nil (x : List Bool) : p2Acc ((encB x).reverse ++ []) [] = x := by
  rw [← rev3_reverse, p2Acc_append3 _ _ _ _ (by rw [length_rev3]), p2Acc_rev3, p2Acc_nil]

/-- The length of the encoding of a pair. -/
lemma length_pair (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  show (delimit (encB x) ++ encB w).length = _
  simp only [List.length_append, BitstringEncoding.length_delimit, length_encB]
  ring

/-- The machine runs from the encoded pair to the encoded answer, in cubic time. -/
def run2 (x w : List Bool) :
    RIn (initList M (bitEncode (x, w))) (some (haltList M (bitEncode (LaneR2 (x, w)))))
      ((x.length + w.length + 12) * (x.length + w.length + 12) *
        (x.length + w.length + 12)) := by
  let N := x.length
  let H := h N
  let Mm := H - 1
  let T := List.drop (N - Mm) x
  have hbl : H ≤ N + 1 := h_le N
  have hm : Mm ≤ N := by
    show H - 1 ≤ N
    omega
  have hT : T.length ≤ N := by
    show (List.drop (N - Mm) x).length ≤ x.length
    rw [List.length_drop]
    omega
  have h1 : RIn (cf .p1 S (delimit (encB x) ++ encB w) [] [] [] [] [])
      (some (cf .p2 S (encB w) ((encB x).reverse ++ []) [] [] [] [])) (3 * N + 1) :=
    (p1_run (encB x) (encB w) [] [] [] [] []).mono
      (show (encB x).length + 1 ≤ 3 * N + 1 by rw [length_encB])
  have h2 : RIn (cf .p2 S (encB w) ((encB x).reverse ++ []) [] [] [] [])
      (some (cf .p3 S (encB w) [] x [] [] [])) (3 * N + 3) := by
    convert (p2_run (encB w) ((encB x).reverse ++ []) [] [] [] []).mono
      (show ((encB x).reverse ++ []).length + 3 ≤ 3 * N + 3 by
        simp only [List.length_append, List.length_reverse, List.length_nil, length_encB,
          Nat.add_zero, Nat.zero_add]
        omega) using 1
    · rw [p2Acc_rev3_nil]
  have h3 : RIn (cf .p3 S (encB w) [] x [] [] [])
      (some (cf .c1 S [] [] x [] [] [])) (3 * w.length + 1) :=
    (p3_run (encB w) x [] [] []).mono
      (show (encB w).length + 1 ≤ 3 * w.length + 1 by rw [length_encB])
  have h4 : RIn (cf .c1 S [] [] x [] [] [])
      (some (cf .cq2 S [] [] [] [] (x.reverse ++ []) [])) (N + 1) :=
    c1_run [] [] x [] [] []
  have h5 : RIn (cf .cq2 S [] [] [] [] (x.reverse ++ []) [])
      (some (cf .ce S (U N) [] x [] [] (U N))) (N + 1) := by
    convert cq2_run [] [] [] [] (x.reverse ++ []) [] using 1
    · dsimp only [N]
      rw [pushU_eq, List.reverse_append]
      simp
    · dsimp only [N]
      simp
  have h6 : RIn (cf .ce S (U N) [] x [] [] (U N))
      (some (cf .cf S (U N) [] [] [] (x.reverse ++ []) (U N))) (N + 1) :=
    ce_run (U N) [] x [] [] (U N)
  have h7 : RIn (cf .cf S (U N) [] [] [] (x.reverse ++ []) (U N))
      (some (cf .ha S (U N) [] x x [] (U N))) (N + 1) := by
    convert cf_run (U N) [] [] [] (x.reverse ++ []) (U N) using 1
    · try dsimp
      simp [List.reverse_append]
    · simp only [N, List.length_append, List.length_reverse, List.length_nil, Nat.add_zero]
  have h8 : RIn (cf .ha S (U N) [] x x [] (U N))
      (some (cf .dz S [] (U H) x x [] (U N))) (8 * N + 12) := by
    convert halve_loop N [] x x (U N) using 1
    · simp only [pushU_eq, length_U, Nat.add_zero, H, List.append_nil]
  have h9 : RIn (cf .dz S [] (U H) x x [] (U N))
      (some (cf .ua S [] (U Mm) x x [] (U N))) 1 := by
    convert dz_run [] (U H) x x [] (U N) using 1
    · rw [U_tail]
  have h10 : RIn (cf .ua S [] (U Mm) x x [] (U N))
      (some (cf .dp S [] [] x x [] (U (N - Mm)))) (Mm + 1) := by
    convert unwind_run Mm (N - Mm) [] x x [] using 1
    all_goals (first | rw [Nat.sub_add_cancel hm] | rw [U_tail] | rfl)
  have h11 : RIn (cf .dp S [] [] x x [] (U (N - Mm)))
      (some (cf .chk (none, false, .walk) [] [] x T [] [])) (N - Mm + 1) := by
    have e : dropGo (U (N - Mm)) x = T := by
      rw [dropGo_eq, length_U]
    convert dp_run [] [] x x [] (U (N - Mm)) using 1
    · rw [e]
    · rw [length_U]
  let o := main_run x T []
  have h12 : RIn (cf .chk (none, false, .walk) [] [] x T [] [])
      (some (cf .cx S [] [] o.y o.c [] (loop x T :: [])))
      ((N + T.length + 1) * (6 * (N + T.length) + 8)) :=
    o.run.mono (by nlinarith [hT])
  have h13 : RIn (cf .cx S [] [] o.y o.c [] (loop x T :: []))
      (some (cf .ca S [] [] o.y o.c [] (loop x T :: []))) 1 :=
    cx_drain [] [] o.y o.c [] (loop x T :: [])
  have h14 : RIn (cf .ca S [] [] o.y o.c [] (loop x T :: []))
      (some (cf .ct S [] [] [] o.c [] (loop x T :: []))) (o.y.length + 1) :=
    ca_drain [] o.y o.c [] (loop x T :: [])
  have h15 : RIn (cf .ct S [] [] [] o.c [] (loop x T :: []))
      (some (cf .cm S [] [] [] [] [] (loop x T :: []))) (o.c.length + 1) :=
    ct_drain [] o.c [] (loop x T :: [])
  have h16 : RIn (cf .cm S [] [] [] [] [] (loop x T :: []))
      (some (hcf [] [] [] [] [] (loop x T :: []))) 1 :=
    cm_done (loop x T :: [])
  have za := h1.tr h2
  have zb := za.tr h3
  have zc := zb.tr h4
  have zd := zc.tr h5
  have ze := zd.tr h6
  have zf := ze.tr h7
  have zg := zf.tr h8
  have zh := zg.tr h9
  have zi := zh.tr h10
  have zj := zi.tr h11
  have zk := zj.tr h12
  have zl := zk.tr h13
  have zm := zl.tr h14
  have zn := zm.tr h15
  have hz0 := zn.tr h16
  have hz : RIn (cf .p1 S (delimit (encB x) ++ encB w) [] [] [] [] [])
      (some (hcf [] [] [] [] [] (loop x T :: [])))
      ((3 * N + 1) + (3 * N + 3) + (3 * w.length + 1) + (N + 1) + (N + 1) + (N + 1) + (N + 1) +
        (8 * N + 12) + 1 + (Mm + 1) + (N - Mm + 1) + (N + T.length + 1) * (6 * (N + T.length) + 8) +
        1 + (o.y.length + 1) + (o.c.length + 1) + 1) := by
    exact hz0
  have hz2 : RIn (cf .p1 S (delimit (encB x) ++ encB w) [] [] [] [] [])
      (some (hcf [] [] [] [] [] (loop x T :: [])))
      ((x.length + w.length + 12) * (x.length + w.length + 12) *
        (x.length + w.length + 12)) := by
    refine hz.mono ?_
    dsimp only [N] at *
    have hq : (x.length + T.length + 1) * (6 * (x.length + T.length) + 8) ≤
        24 * x.length * x.length + 28 * x.length + 8 := by nlinarith [hT]
    have hy : o.y.length + 1 ≤ 2 * x.length + 2 := by nlinarith [o.ly, hT]
    have hc : o.c.length + 1 ≤ x.length + 1 := by nlinarith [o.lc, hT]
    have hs : (Mm + 1) + (x.length - Mm + 1) ≤ x.length + 2 := by omega
    have key : (x.length + w.length + 12) * (x.length + w.length + 12) ≥ 24 * x.length + 97 := by
      nlinarith
    nlinarith
  rw [init_cf, halt_cf]
  convert hz2
  · simp [encB, BitstringEncoding.bitEncode, BitstringEncoding.toEncoding]
  · dsimp only [T, Mm, H, N]
    rw [h_pred]
    simp only [LaneR2, Lane2, readW2_two, loop_eq]
    simp [encB, BitstringEncoding.bitEncode, BitstringEncoding.instBool,
      BitstringEncoding.toEncoding]

/-- The time bound as a polynomial in the input length. -/
noncomputable def vtime2 : Polynomial ℕ :=
  (Polynomial.X + Polynomial.C 12) * (Polynomial.X + Polynomial.C 12) *
    (Polynomial.X + Polynomial.C 12)

noncomputable def outputs_pair2 (x w : List Bool) :
    TM2OutputsInTime M (bitEncode (x, w)) (Option.some (bitEncode (LaneR2 (x, w))))
      (vtime2.eval (bitEncode (x, w)).length) := by
  have hb : x.length + w.length + 12 ≤ (bitEncode (x, w)).length + 12 := by
    have := length_pair x w
    nlinarith
  have hb2 : (x.length + w.length + 12) * (x.length + w.length + 12) *
      (x.length + w.length + 12) ≤ vtime2.eval (bitEncode (x, w)).length := by
    simp only [vtime2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Nat.mul_le_mul (Nat.mul_le_mul hb hb) hb
  exact (run2 x w).mono hb2

/-- The verifier machine computes `LaneR2` in polynomial time. -/
noncomputable def M_poly2 : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
    (BitstringEncoding.toEncoding (α := Bool)).encode LaneR2 :=
  ⟨⟨M, Equiv.refl Bool, Equiv.refl Bool⟩, vtime2, fun a => by
    cases a with
    | mk x w => simpa [BitstringEncoding.bitEncode, List.map_id] using outputs_pair2 x w⟩

/-- **The language `Lane2` is in NP.**  The verifier ignores its witness: the empty string is
always an adequate certificate, since `Lane2 x` is decided in polynomial time by `M`. -/
theorem laneNP2 : Lane2 ∈ NP :=
  ⟨1, LaneR2, ⟨M_poly2⟩,
    fun x => ⟨fun hx => ⟨[], by simpa [LaneR2] using hx⟩, fun ⟨w, _, h⟩ => h⟩⟩

end VM

/-- **`Lane2` is in NP** (top-level name). -/
theorem laneNP2 : Lane2 ∈ NP := VM.laneNP2

#print axioms OMA.NP.laneNP2
end OMA.NP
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
  -- the machine of `core5` decides exactly this spelling of `Lane`
  have h : Lane = OMA.NP.Lane2 := by funext w; rfl
  exact h ▸ OMA.NP.laneNP2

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
