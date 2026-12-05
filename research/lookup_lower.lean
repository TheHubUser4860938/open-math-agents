import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The truth-table lookup function needs `2^m / (16*m)` gates

A **super-linear circuit lower bound for one concrete function**, in the gate-list model of
the merged reductions `ComplexityTheory.P_ne_NP.R3` and `ComplexityTheory.P_ne_NP.R6` and of
the counting core `research/hard_tables.lean`.

The model here adds the one thing a lower bound needs and the R6 model leaves implicit:
**two free constant wires**. Wire `0` is `false`, wire `1` is `true`, wires `2 .. n+1` are
the `n` inputs, and wire `n + 2 + k` is the output of gate `k`. Because the constants are
wires and not gates, **pinning an input to a constant costs no gates at all**: `pin` sends a
code on `n` inputs with a budget of `s` gates to a code on `n - j` inputs with the *same*
budget `s`, and `pin_runList` says it computes the same function.

The function: an instance is a truth table of `2^m` bits followed by an `m`-bit address,
and the value is the table at that address (`lookup`). This is the language
`LOOKUP = { t # a : t[a] = 1 }`, decidable in linear time, so it is in `P` and hence in `NP`
once the machine model is engaged.

**The lower bound** (`lookup_hard`): if there are fewer codes on `m` inputs with budget `s`
than there are tables on `m` bits, then no code on `2^m + m` inputs with budget `s` computes
the lookup. Reading `s = 2^m / (16*m)` off the count (`lookup_concrete`): at every length
`N = 2^m + m` with `m ≥ 16` the lookup function needs at least `2^m / (16*m)` gates, i.e.
`Ω(N / log N)` gates as a function of the instance length.

Why this is the right piece of `ComplexityTheory.P_ne_NP.R6.H2`: that half asks for one
language in `NP` with no polynomial-size family of circuits. The instance-carries-its-own-
advice trick above is what makes a *fixed* language hard — the table is part of the input, so
the language has no non-uniform advice to hide behind — and the free-constant pinning is what
keeps the budget honest. `Ω(N / log N)` is the `d = 1` slice; the open half is the same
argument at a padded length.

Reference for the shape of the bound: Arora-Barak (2009) Theorem 6.5 counts gate lists
against truth tables.
-/

namespace OMA.LookupLower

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

/-- **The diagonal**: pinning the table wires leaves a code on the `m` address wires that
computes the pinned table. -/
theorem pin_lookup {m s : ℕ} (d : Code (2 ^ m + m) s) (τ : (Fin m → Bool) → Bool)
    (hdec : ∀ w : List Bool, w.length = 2 ^ m + m → Code.runList d w = lookup m w)
    (x : Fin m → Bool) :
    Code.runList (pin (tableBits m τ) d) (List.ofFn x) = τ x := by
  have htb : (List.ofFn (tableBits m τ)).length = 2 ^ m := List.length_ofFn
  have hxl : (List.ofFn x).length = m := List.length_ofFn
  have hl : (List.ofFn (tableBits m τ) ++ List.ofFn x).length = 2 ^ m + m := by
    rw [List.length_append, htb, hxl]
  have hlen : (List.ofFn (tableBits m τ) ++ List.ofFn x).length - m =
      (List.ofFn (tableBits m τ)).length := by
    rw [List.length_append, hxl]
    omega
  have hlt2 : addrBits (List.ofFn x) < 2 ^ m :=
    Nat.lt_of_lt_of_eq (addrBits_lt (List.ofFn x)) (congrArg (fun k => 2 ^ k) hxl)
  have hlt : addrBits (List.ofFn x) < (List.ofFn (tableBits m τ)).length := by
    rw [htb]
    exact hlt2
  rw [pin_runList, hdec _ hl, lookup, hlen, drop_length_append, readW,
    if_neg (by omega : ¬ (2 + addrBits (List.ofFn x) = 0)),
    if_neg (by omega : ¬ (2 + addrBits (List.ofFn x) = 1)), Nat.add_sub_cancel_left,
    getD_append_left (l := List.ofFn (tableBits m τ)) (l' := List.ofFn x) (d := false)
      (n := addrBits (List.ofFn x)) (h := hlt),
    getD_ofFn (f := tableBits m τ) (k := addrBits (List.ofFn x)) (hk := hlt2)]
  simp only [tableBits]
  congr 1
  exact eq_ofFn_addrBits m x

/-! ## The lower bound -/

/-- **The lookup function needs more than `s` gates**, whenever there are fewer codes on `m`
inputs with a budget of `s` gates than there are tables on `m` bits: an instance of length
`2^m + m` carries its own advice, so a code for the lookup must realize every table. -/
theorem lookup_hard (m s : ℕ)
    (h : (16 * (m + s + 2) ^ 2 + 1) ^ (s + 1) * (m + s + 2) < 2 ^ 2 ^ m) :
    ¬ ∃ d : Code (2 ^ m + m) s,
      ∀ w : List Bool, w.length = 2 ^ m + m → Code.runList d w = lookup m w := by
  rintro ⟨d, hdec⟩
  obtain ⟨τ, hτ⟩ := exists_hard m s h
  have hEq : Code.runCode (pin (tableBits m τ) d) = τ := by
    funext x
    exact pin_lookup d τ hdec x
  exact hτ _ hEq

/-! ## The concrete budget -/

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

/-- **A checked super-linear circuit lower bound for one concrete function.** At every
length `2^m + m` with `m ≥ 16`, the truth-table lookup function has no circuit with
`2^m / (16*m)` gates. As a function of the instance length `N = 2^m + m`, the budget is
`Ω(N / log N)`. -/
theorem lookup_concrete (m : ℕ) (hm : 16 ≤ m) :
    ¬ ∃ d : Code (2 ^ m + m) (2 ^ m / (16 * m)),
      ∀ w : List Bool, w.length = 2 ^ m + m → Code.runList d w = lookup m w :=
  lookup_hard m (2 ^ m / (16 * m)) (count_lt m hm)

end OMA.LookupLower
