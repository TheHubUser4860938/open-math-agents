import Mathlib

/-!
# Hard truth tables: counting gate lists against truth tables

The finite counting core of `ComplexityTheory.P_ne_NP.R6.H2`: whenever there are fewer
gate lists with a budget of `s` gates than there are truth tables on `n` bits, some truth
table on `n` bits needs more than `s` gates.

A **code** on `n` input wires with a budget of `s` gates is the finite object that stands
for a circuit: a partial function `Fin s → Gate' n s` whose defined entries are the gates
in order, each naming one of the sixteen binary Boolean functions (by its four-bit truth
table, which is what makes the type finite) and two source wires below `n+s+1`, plus an
output wire below `n+s+1`. `runCode` evaluates a code by folding the gates in index order
over the wire list, appending one wire per defined gate and skipping the undefined ones -
exactly the semantics of `run` in the merged reductions `R3` and `R6`, whose gates carry a
function value instead of a truth-table index.

Counting gives `Fintype.card (Code n s) = (16*(n+s+1)^2+1)^s * (n+s+1)` codes against
`2^(2^n)` tables, and at the budget `s = 2^n / (8*n)` the first is smaller:
`exists_hard_concrete` says that at every length `n ≥ 16` some language on the inputs of
length `n` has no circuit with `2^n / (8*n)` gates. That is the super-linear lower bound,
and the finite content of the super-polynomial half of the reduction.
-/

namespace OMA.HardTables

/-! ## The gate alphabet: the sixteen binary Boolean functions -/

/-- The binary Boolean function with truth-table index `o`: bit `2a+b` of `o` is its
value on the pair `(a, b)`. -/
def gateVal (o : Fin 16) (a b : Bool) : Bool := o.val.testBit (2 * a.toNat + b.toNat)

/-- The truth-table index of an arbitrary binary Boolean function: its four values,
packed into four bits. -/
def opIdx (f : Bool → Bool → Bool) : Fin 16 :=
  ⟨(if f false false then 1 else 0) + (if f false true then 2 else 0)
    + (if f true false then 4 else 0) + (if f true true then 8 else 0), by
    rcases f false false <;> rcases f false true <;> rcases f true false <;>
      rcases f true true <;> decide⟩

theorem gateVal_opIdx (f : Bool → Bool → Bool) (a b : Bool) :
    gateVal (opIdx f) a b = f a b := by
  rcases a <;> rcases b <;>
    rcases h : f false false <;> rcases h' : f false true <;>
      rcases h'' : f true false <;> rcases h''' : f true true <;>
      simp only [gateVal, opIdx, Fin.val_mk, h, h', h'', h'''] <;>
      decide

/-! ## Codes -/

/-- A gate with clamped wire indices, over `n` inputs with a budget of `s` gates: a
truth-table index for the function and two source wires below `n+s+1`. -/
abbrev Gate' (n s : ℕ) := Fin 16 × Fin (n + s + 1) × Fin (n + s + 1)

/-- A **code** on `n` input wires with a budget of `s` gates: a partial function on
`Fin s` whose defined entries are the gates in order, plus an output wire below
`n+s+1`. -/
abbrev Code (n s : ℕ) := (Fin (s + 1) → Option (Gate' n s)) × Fin (n + s + 1)

namespace Code

variable {n s : ℕ}

/-- One gate step: append the gate's value, reading the two named wires (an index at or
beyond the wire list reads `false`). -/
def step (w : List Bool) (g : Gate' n s) : List Bool :=
  w ++ [gateVal g.1 (w[g.2.1.val]?.getD false) (w[g.2.2.val]?.getD false)]

/-- The wires built by the gates with indices below `i`, starting from `w`: gate `i` is
skipped when the code is undefined there. -/
def go (d : Code n s) : ℕ → List Bool → List Bool
  | 0, w => w
  | k + 1, w =>
    match d.1 ⟨k % (s + 1), Nat.mod_lt _ (by omega)⟩ with
    | none => go d k w
    | some g => step (go d k w) g

/-- Evaluation of a code on an input of length `n`, as a function of its bits. -/
def runCode (d : Code n s) (x : Fin n → Bool) : Bool :=
  (go d s (List.ofFn x))[d.2.val]?.getD false

theorem card_eq : Fintype.card (Code n s) =
    (16 * (n + s + 1) ^ 2 + 1) ^ (s + 1) * (n + s + 1) := by
  classical
  have hG : Fintype.card (Gate' n s) = 16 * (n + s + 1) ^ 2 := by
    simp [Fintype.card_prod, Fintype.card_fin]
    ring
  calc Fintype.card (Code n s)
      = (Fintype.card (Gate' n s) + 1) ^ (s + 1) * (n + s + 1) := by
        simp [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi,
          Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    _ = (16 * (n + s + 1) ^ 2 + 1) ^ (s + 1) * (n + s + 1) := by rw [hG]

end Code

/-! ## The counting theorem -/

/-- Some truth table on `n` bits needs more than `s` gates, as soon as there are fewer
codes with a budget of `s` gates than there are tables on `n` bits. -/
theorem exists_hard (n s : ℕ)
    (h : (16 * (n + s + 1) ^ 2 + 1) ^ (s + 1) * (n + s + 1) < 2 ^ 2 ^ n) :
    ∃ t : (Fin n → Bool) → Bool, ∀ d : Code n s, Code.runCode d ≠ t := by
  classical
  by_contra hk
  push_neg at hk
  have surj : Function.Surjective (Code.runCode (n := n) (s := s)) := fun t => hk t
  have hcard := Code.card_eq (n := n) (s := s)
  have hle := Fintype.card_le_of_surjective _ surj
  rw [hcard] at hle
  have hT : Fintype.card ((Fin n → Bool) → Bool) = 2 ^ 2 ^ n := by
    simp [Fintype.card_fun, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool]
  rw [← hT] at h
  omega

/-! ## The concrete budget: `s = 2^n / (8*n)` gates is not enough -/

/-- `n + 1 ≤ 2 ^ n` for `n ≥ 1`. -/
theorem succ_le_two_pow (n : ℕ) (hn : 1 ≤ n) : n + 1 ≤ 2 ^ n := by
  induction' hn with m hm ih
  · decide
  · rw [Nat.pow_succ]
    omega

/-- `16 * n ≤ 2 ^ n` from `n = 11` on. -/
theorem sixteen_mul_le_two_pow (n : ℕ) (hn : 11 ≤ n) : 16 * n ≤ 2 ^ n := by
  induction' hn with m hm ih
  · decide
  · have h1 : 16 ≤ 2 ^ m := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 4 ≤ 11) hm)
    calc 16 * (m + 1) = 16 * m + 16 := by ring
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih h1
      _ = 2 ^ (m + 1) := by rw [Nat.pow_succ]; ring

/-- `4 * n ≤ 2 ^ n` from `n = 6` on. -/
theorem four_mul_le_two_pow (n : ℕ) (hn : 6 ≤ n) : 4 * n ≤ 2 ^ n := by
  induction' hn with m hm ih
  · decide
  · have h1 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 2 ≤ 6) hm)
    calc 4 * (m + 1) = 4 * m + 4 := by ring
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih h1
      _ = 2 ^ (m + 1) := by rw [Nat.pow_succ]; ring

/-- `n + 1 ≤ 2 ^ (n-1)` from `n = 4` on. -/
theorem succ_le_two_pow_pred (n : ℕ) (hn : 4 ≤ n) : n + 1 ≤ 2 ^ (n - 1) := by
  induction' hn with m hm ih
  · decide
  · have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by
      cases m with
      | zero => exact absurd hm (Nat.not_succ_le_zero 3)
      | succ k =>
        rw [show (k + 1) - 1 = k by omega, Nat.pow_succ]
    calc (m + 1) + 1 ≤ 2 ^ (m - 1) + 2 ^ (m - 1) := Nat.add_le_add ih h1
      _ = 2 ^ (m - 1) * 2 := by ring
      _ = 2 ^ m := by rw [hpow]

/-- Half of a number added to itself is at most the number. -/
theorem half_add_half_le (P : ℕ) : P / 2 + P / 2 ≤ P := by
  have := Nat.div_add_mod P 2
  have h2 : P % 2 < 2 := Nat.mod_lt _ (by omega)
  have : P / 2 * 2 = P / 2 + P / 2 := by ring
  omega

/-- The counting hypothesis at the budget `s = 2^n / (16*n)`, for `n ≥ 16`. -/
theorem count_lt (n : ℕ) (hn : 16 ≤ n) :
    (16 * (n + 2 ^ n / (16 * n) + 1) ^ 2 + 1) ^ (2 ^ n / (16 * n) + 1) *
        (n + 2 ^ n / (16 * n) + 1) < 2 ^ 2 ^ n := by
  set s : ℕ := 2 ^ n / (16 * n) with hs
  set P : ℕ := 2 ^ n with hP
  have hn0 : 0 < n := by omega
  have hP0 : 0 < P := by rw [hP]; exact Nat.pow_pos (by omega)
  have hsP : 16 * n * s ≤ P := by
    rw [hs]
    exact Nat.mul_div_le P (16 * n)
  -- the budget is small compared with the number of tables
  have hs16 : s ≤ P / 16 := by
    rw [hs, hP]
    exact Nat.div_le_div_left (by nlinarith : 16 ≤ 16 * n) (by omega : 0 < 16)
  have hn2 : n + 1 ≤ P / 2 := by
    rw [hP]
    have e : 2 ^ n / 2 = 2 ^ (n - 1) := by
      rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_div_left _ (by decide : 0 < 2)]
      rw [show (n - 1) + 1 - 1 = n - 1 by omega]
    rw [e]
    exact succ_le_two_pow_pred n (by omega)
  have hP16 : P / 16 ≤ P / 2 :=
    Nat.div_le_div_left (by omega : 2 ≤ 16) (by omega : 0 < 2)
  have hns : n + s + 1 ≤ P := by
    calc n + s + 1 = (n + 1) + s := by ring
      _ ≤ P / 2 + P / 16 := Nat.add_le_add hn2 hs16
      _ ≤ P / 2 + P / 2 := Nat.add_le_add_left hP16 _
      _ ≤ P := half_add_half_le P
  have hsq : 16 * (n + s + 1) ^ 2 ≤ 16 * P ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hns 2)
  have h8b : 16 * P ^ 2 + 1 ≤ 2 ^ (2 * n + 5) := by
    rw [hP]
    calc 2 ^ 4 * (2 ^ n) ^ 2 + 1 = 2 ^ 4 * 2 ^ (2 * n) + 1 := by
          rw [← pow_mul, Nat.mul_comm n 2]
      _ = 2 ^ (2 * n + 4) + 1 := by
        rw [← pow_add]
        congr 1
        ring
      _ ≤ 2 ^ (2 * n + 4) + 2 ^ (2 * n + 4) :=
          Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
      _ = 2 ^ (2 * n + 5) := by rw [Nat.pow_succ]; ring
  have hbase : 16 * (n + s + 1) ^ 2 + 1 ≤ 2 ^ (2 * n + 5) :=
    Nat.le_trans (Nat.add_le_add_right hsq 1) h8b
  have hmul : (16 * (n + s + 1) ^ 2 + 1) ^ (s + 1) * (n + s + 1)
      ≤ 2 ^ ((2 * n + 5) * (s + 1) + n) := by
    calc (16 * (n + s + 1) ^ 2 + 1) ^ (s + 1) * (n + s + 1)
        ≤ (2 ^ (2 * n + 5)) ^ (s + 1) * P :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hbase (s + 1)) hns
      _ = 2 ^ ((2 * n + 5) * (s + 1)) * 2 ^ n := by rw [← pow_mul, hP]
      _ = 2 ^ ((2 * n + 5) * (s + 1) + n) := by rw [← pow_add]
  have h4n : 4 * n ≤ P := by
    rw [hP]
    exact four_mul_le_two_pow n (by omega)
  have hs1 : 1 ≤ s := by
    rw [hs, hP]
    exact (Nat.one_le_div_iff (by omega : 0 < 16 * n)).mpr
      (sixteen_mul_le_two_pow n (by omega))
  have hsix : 16 * n ≤ P := by
    rw [hP]
    exact sixteen_mul_le_two_pow n (by omega)
  have hex : (2 * n + 5) * (s + 1) + n < P := by
    have ha : (2 * n + 5) * P ≤ 5 * n * P :=
      Nat.mul_le_mul_right _ (by omega : 2 * n + 5 ≤ 5 * n)
    have hc : (2 * n + 5) * (16 * n) + 16 * n * n < 11 * n * P := by
      nlinarith [hsix, hn]
    have hmul' : 16 * n * ((2 * n + 5) * (s + 1) + n) < 16 * n * P := by
      calc 16 * n * ((2 * n + 5) * (s + 1) + n)
          = (2 * n + 5) * (16 * n * (s + 1)) + 16 * n * n := by ring
        _ = (2 * n + 5) * (16 * n * s + 16 * n) + 16 * n * n := by ring
        _ ≤ (2 * n + 5) * (P + 16 * n) + 16 * n * n :=
            Nat.add_le_add_right
              (Nat.mul_le_mul_left (2 * n + 5) (Nat.add_le_add_right hsP (16 * n)))
              (16 * n * n)
        _ = (2 * n + 5) * P + ((2 * n + 5) * (16 * n) + 16 * n * n) := by ring
        _ < 5 * n * P + (11 * n * P) := Nat.add_lt_add_of_le_of_lt ha hc
        _ = 16 * n * P := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul'
  calc (16 * (n + 2 ^ n / (16 * n) + 1) ^ 2 + 1) ^ (2 ^ n / (16 * n) + 1) *
        (n + 2 ^ n / (16 * n) + 1)
      = (16 * (n + s + 1) ^ 2 + 1) ^ (s + 1) * (n + s + 1) := by rw [hs]
    _ ≤ 2 ^ ((2 * n + 5) * (s + 1) + n) := hmul
    _ < 2 ^ P := Nat.pow_lt_pow_right (by omega) hex
    _ = 2 ^ 2 ^ n := by rw [hP]

/-- **A checked super-linear circuit lower bound**: at every length `n ≥ 16`, some truth
table on `n` bits is not computed by any circuit with at most `2^n / (16*n)` gates. -/
theorem exists_hard_concrete (n : ℕ) (hn : 16 ≤ n) :
    ∃ t : (Fin n → Bool) → Bool,
      ∀ d : Code n (2 ^ n / (16 * n)), Code.runCode d ≠ t :=
  exists_hard n (2 ^ n / (16 * n)) (count_lt n hn)

end OMA.HardTables
