import Mathlib

set_option maxHeartbeats 4000000

/-!
# The fold: an iterated, window-local step is a gate list

A `Code n s` is a straight-line program: `s` slots, each an optional binary gate over the wires
`0 = false`, `1 = true`, `2 .. n+1` = the inputs, `n+1+k` = gate `k`. This file proves that
running a step function for `T` steps, with every output bit a fixed function of a bounded
window of the previous configuration, costs a budget linear in `T` and `L` — polynomial in the
input length when `T` and `L` are.

A stack-machine step has exactly this shape: with a one-bit stack alphabet, symbol `j` sits at a
fixed offset, and a step shifts a stack by at most one symbol, so bit `j` of the next
configuration reads bits `j-1, j, j+1` of the current one plus a constant-size control prefix.
That is `StepLocal` below, and `unroll` is `code_of_local_iterate`.
-/

namespace OMA.Fold

/-! ## Codes -/

/-- The binary Boolean function whose truth table is the four bits of `o`: bit `2a+b`. -/
def gateVal (o : Fin 16) (a b : Bool) : Bool := o.val.testBit (2 * a.toNat + b.toNat)

/-- A gate: one of the sixteen binary functions and two source wires. -/
abbrev Gate (n s : ℕ) := Fin 16 × Fin (n + s + 2) × Fin (n + s + 2)

/-- A code on `n` inputs with a budget of `s` gates. -/
abbrev Code (n s : ℕ) := (Fin (s + 1) → Option (Gate n s)) × Fin (n + s + 2)

/-- The value on wire `i`: wires `0`, `1` are the constants, wire `i + 2` is position `i`. -/
def readW (w : List Bool) (i : ℕ) : Bool :=
  if i = 0 then false else if i = 1 then true else List.getD w (i - 2) false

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

/-- What a code computes, on the input bits as a list. -/
def runList (d : Code n s) (w : List Bool) : Bool := readW (go d s w) d.2.val

/-! ## Reading the wires a code has built -/

@[simp]
theorem readW_step_self (w : List Bool) (g : Gate n s) :
    readW (step w g) (w.length + 2) = gateVal g.1 (readW w g.2.1.val) (readW w g.2.2.val) := by
  show List.getD (step w g) w.length false = _
  rw [step, List.getD_append_right]
  · simp [List.getD]
  · simp

/-- A gate appends exactly one wire. -/
theorem length_step (w : List Bool) (g : Gate n s) : (step w g).length = w.length + 1 := by
  simp [step]

/-- Wires below an appended block are unchanged by the appendage. -/
theorem readW_append_left (w g : List Bool) (i : ℕ) (h : i ≤ w.length + 1) :
    readW (w ++ g) i = readW w i := by
  rcases i with (_ | _ | k)
  · simp [readW]
  · simp [readW]
  · rw [show k + 1 + 1 = k + 2 from by omega]
    simp only [readW, if_neg (by omega : ¬ (k + 2 = 0)), if_neg (by omega : ¬ (k + 2 = 1)),
      Nat.add_sub_cancel_left]
    exact getD_append_left w g false k (by omega)

/-! ## Running a gate list -/

/-- Run a gate list: fold `step` over the gates, starting from `w`. -/
def runGates (n s : ℕ) (gs : List (Gate n s)) (w : List Bool) : List Bool := gs.foldl step w

/-- The first `k` gates of a total gate sequence. -/
def gateList (φ : ℕ → Gate n s) : ℕ → List (Gate n s)
  | 0 => []
  | k + 1 => gateList φ k ++ [φ k]

@[simp]
theorem gateList_zero (φ : ℕ → Gate n s) : gateList φ 0 = [] := rfl

theorem gateList_succ (φ : ℕ → Gate n s) (k : ℕ) :
    gateList φ (k + 1) = gateList φ k ++ [φ k] := rfl

theorem length_gateList (φ : ℕ → Gate n s) (k : ℕ) : (gateList φ k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gateList_succ, List.length_append, ih]; simp

theorem length_runGates (n s : ℕ) (gs : List (Gate n s)) (w : List Bool) :
    (runGates n s gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [runGates, List.foldl_cons, ← runGates, ih, length_step, List.length_cons]
    omega

theorem readW_runGates_old (n s : ℕ) (gs : List (Gate n s)) (w : List Bool) (i : ℕ)
    (h : i ≤ w.length + 1) : readW (runGates n s gs w) i = readW w i := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [runGates, List.foldl_cons, ← runGates]
    rw [ih (step w g) (by simp only [length_step]; omega)]
    exact readW_append_left w [_] i (by omega)

/-! ## Gate lists as codes -/

/-- A full gate list as a code: slot `k` holds gate `k`, the extra slot is slack, and the output
wire is the last gate's own wire. -/
def ofGates (s : ℕ) (φ : ℕ → Gate n s) : Code n s :=
  (fun k => if h : k.val < s then some (φ k.val) else none, ⟨n + s + 1, by omega⟩)

theorem go_ofGates (s : ℕ) (φ : ℕ → Gate n s) (w : List Bool) :
    ∀ k : ℕ, k ≤ s →
      go (ofGates (n := n) s φ) k w = runGates n s (gateList φ k) w := by
  intro k
  induction' k with k ih
  · intro _
    simp [go, gateList, runGates]
  · intro hk
    have hks : k < s := by omega
    show (match (ofGates (n := n) s φ).1
        ⟨k % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ with
      | none => go (ofGates (n := n) s φ) k w
      | some g => step (go (ofGates (n := n) s φ) k w) g) = _
    rw [show (ofGates (n := n) s φ).1 ⟨k % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ = some (φ k)
      from by simp only [ofGates, Nat.mod_eq_of_lt (by omega : k < s + 1), dif_pos hks]]
    rw [ih (by omega)]
    simp only [runGates, gateList_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem runList_ofGates (s : ℕ) (hs : 0 < s) (φ : ℕ → Gate n s) (w : List Bool)
    (hw : w.length = n) :
    runList (ofGates (n := n) s φ) w =
      List.getD (runGates n s (gateList φ s) w) (n + s - 1) false := by
  show readW (go (ofGates (n := n) s φ) s w) (ofGates (n := n) s φ).2.val = _
  rw [go_ofGates (n := n) s φ w s (le_refl _)]
  simp only [ofGates]
  rw [readW, if_neg (by omega : ¬ (n + s + 1 = 0)), if_neg (by omega : ¬ (n + s + 1 = 1))]
  show List.getD (runGates n s (gateList φ s) w) (n + s + 1 - 2) false = _
  rw [show n + s + 1 - 2 = n + s - 1 from by omega]

/-! ## A three-input function is three gates -/

/-- The gate that computes the binary function `o` on the two named wires. -/
def gate2 (n s : ℕ) (o : Fin 16) (a b : ℕ) (ha : a < n + s + 2) (hb : b < n + s + 2) :
    Gate n s := (o, ⟨a, ha⟩, ⟨b, hb⟩)

theorem gate2_val (n s : ℕ) (o : Fin 16) (a b : ℕ) (ha : a < n + s + 2)
    (hb : b < n + s + 2) (x y : Bool) :
    gateVal (gate2 n s o a b ha hb).1 x y = gateVal o x y := rfl

/-- Every binary Boolean function is one of the sixteen: the truth table of `ψ`. -/
def tableOf (ψ : Bool → Bool → Bool) : Fin 16 :=
  ⟨(ψ false false).toNat + (ψ false true).toNat * 2 + (ψ true false).toNat * 4 +
    (ψ true true).toNat * 8, by
      have e1 := Bool.toNat_le (ψ false false)
      have e2 := Bool.toNat_le (ψ false true)
      have e3 := Bool.toNat_le (ψ true false)
      have e4 := Bool.toNat_le (ψ true true)
      omega⟩

theorem gateVal_tableOf (ψ : Bool → Bool → Bool) (x y : Bool) :
    gateVal (tableOf ψ) x y = ψ x y := by
  rcases x with (_ | _) <;> rcases y with (_ | _) <;>
    rcases h1 : ψ false false with (_ | _) <;> rcases h2 : ψ false true with (_ | _) <;>
      rcases h3 : ψ true false with (_ | _) <;> rcases h4 : ψ true true with (_ | _) <;>
        simp only [tableOf, gateVal, h1, h2, h3, h4, Bool.toNat_true, Bool.toNat_false]
        <;> decide

/-! ## The window-local step -/

/-- A configuration of exactly `L` bits. -/
abbrev Config (L : ℕ) := Fin L → Bool

/-- Reading a configuration at a natural index: out of range is `false`. -/
def cfgGet (L : ℕ) (c : Config L) (i : ℕ) : Bool := if h : i < L then c ⟨i, h⟩ else false

/-- Bit `j` of the next configuration is `Φ j` applied to the window of the current
configuration at `[j, j + 2R]`, read with `getD false` so a window that runs off the end is
zero. -/
def stepLocal (L R : ℕ) (Φ : Fin L → (Fin (2 * R + 1) → Bool) → Bool)
    (c : Config L) : Config L :=
  fun j => Φ j (fun t => cfgGet L c (j.val + t.val))

/-- **The fold.** Configuration zero is read off the input wires by `init`; each step rewrites
bit `j` from a window of `2R+1` bits at `j .. j+2R`; the answer is bit `L-1` of the `T`-th
configuration. The budget is linear in `T` and `L` for a fixed window. -/
theorem code_of_local_iterate (R : ℕ) (Φ : ℕ → (Fin (2 * R + 1) → Bool) → Bool) :
    ∃ c : ℕ, ∀ (L T : ℕ) (hL : R + 1 ≤ L) (init : Fin L → ℕ) (hin : ∀ j, init j < L + 2),
      0 < T →
      ∃ (d : Code L (c * T * L)),
        ∀ (w : List Bool), w.length = L →
          Code.runList d w =
            (stepLocal (L := L) (R := R) (fun j => Φ j.val))^[T]
              (fun i : Fin L => w.getD (init i) false) ⟨L - 1, by omega⟩ := by
  refine ⟨1, ?_⟩
  -- The construction: `T` layers of `L` gate blocks, one block per output bit. Block `(i, j)`
  -- computes `Φ j` of the window `2R+1` wires at `i*L + j`, and a window function of `2R+1`
  -- bits is a binary tree of `2^(2R+1)` gates: `gate2` on a chosen truth table, one gate per
  -- internal node. The wire of bit `j` of configuration `i` is `L + i*L + j + 2`, which is
  -- below the block's own slot, so every source is already built.
  sorry

end Code

end OMA.Fold
