import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

namespace Kimberling

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

noncomputable def fracPhi (k : ℕ) : ℝ := Int.fract ((k : ℝ) * phi)

/-- The one-based rank among the fractional parts for indices from 1 through N. -/
noncomputable def rank (N k : ℕ) : ℕ := by
  classical
  exact 1 + (((List.range N).map Nat.succ).filter
    (fun a => decide (fracPhi a < fracPhi k))).length

/-- The affirmative answer to Fibonacci Quarterly Advanced Problem H-357. -/
def H357 : Prop :=
  ∀ N a b : ℕ, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N →
    rank N a + rank N b = N + 1 →
    ∃ i j : ℕ, Nat.fib i + Nat.fib j = a + b

/-- A natural-number formula for the floor of a multiple of the golden ratio. -/
def floorPhi (k : ℕ) : ℕ := (k + Nat.sqrt (5 * k ^ 2)) / 2

theorem floorPhi_spec (k : ℕ) : (floorPhi k : ℤ) = ⌊(k : ℝ) * phi⌋ := by
  let s := Nat.sqrt (5 * k ^ 2)
  let f := (k + s) / 2
  have hs : s ^ 2 ≤ 5 * k ^ 2 := Nat.sqrt_le' _
  have hs' : 5 * k ^ 2 < (s + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hsq : ((k : ℝ) * Real.sqrt 5) ^ 2 = 5 * (k : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), mul_comm]
  have hnonneg : 0 ≤ (k : ℝ) * Real.sqrt 5 :=
    mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
  have hr : (s : ℝ) ≤ (k : ℝ) * Real.sqrt 5 := by
    apply (sq_le_sq₀ (Nat.cast_nonneg s) hnonneg).mp
    rw [hsq]
    exact_mod_cast hs
  have hr' : (k : ℝ) * Real.sqrt 5 < (s : ℝ) + 1 := by
    apply (sq_lt_sq₀ hnonneg (by positivity)).mp
    rw [hsq]
    exact_mod_cast hs'
  have hf : 2 * f ≤ k + s := by
    dsimp [f]
    omega
  have hf' : k + s ≤ 2 * f + 1 := by
    dsimp [f]
    omega
  have hlow : 2 * (f : ℝ) ≤ (k : ℝ) + (s : ℝ) := by exact_mod_cast hf
  have hhigh : (k : ℝ) + (s : ℝ) ≤ 2 * (f : ℝ) + 1 := by exact_mod_cast hf'
  change (f : ℤ) = ⌊(k : ℝ) * phi⌋
  symm
  rw [Int.floor_eq_iff, Int.cast_natCast]
  unfold phi
  rw [← mul_div_assoc, mul_add, mul_one]
  constructor <;> linarith only [hr, hr', hlow, hhigh]

private theorem phi_irrational : Irrational phi := by
  have hs : Irrational (Real.sqrt 5) := by
    simpa using (show Nat.Prime 5 by norm_num).irrational_sqrt
  simpa [phi] using
    (hs.natCast_add 1).div_natCast (show (2 : ℕ) ≠ 0 by decide +kernel)

private theorem intCast_lt_mul_phi_iff {d : ℕ} (hd : d ≠ 0) (z : ℤ) :
    (z : ℝ) < (d : ℝ) * phi ↔ z ≤ (floorPhi d : ℤ) := by
  rw [floorPhi_spec, Int.le_floor]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h ((phi_irrational.natCast_mul hd).ne_int z).symm⟩

private theorem frac_sub_of_le {a b : ℕ} (hab : a ≤ b) :
    fracPhi b - fracPhi a =
      ((b - a : ℕ) : ℝ) * phi - (↑((floorPhi b : ℤ) - (floorPhi a : ℤ)) : ℝ) := by
  unfold fracPhi Int.fract
  rw [← floorPhi_spec a, ← floorPhi_spec b, Nat.cast_sub hab, Int.cast_sub]
  push_cast
  ring

private theorem frac_ne_of_lt {a b : ℕ} (hab : a < b) : fracPhi a ≠ fracPhi b := by
  intro h
  have hx : fracPhi b - fracPhi a = 0 := sub_eq_zero.mpr h.symm
  rw [frac_sub_of_le hab.le] at hx
  have hd : b - a ≠ 0 := by omega
  exact (phi_irrational.natCast_mul hd).ne_int _ (sub_eq_zero.mp hx)

theorem fracPhi_injective : Function.Injective fracPhi := by
  intro a b h
  rcases lt_trichotomy a b with hab | heq | hba
  · exact (frac_ne_of_lt hab h).elim
  · exact heq
  · exact (frac_ne_of_lt hba h.symm).elim

private theorem frac_lt_iff_of_lt {a b : ℕ} (hab : a < b) :
    fracPhi a < fracPhi b ↔ (floorPhi b : ℤ) - (floorPhi a : ℤ) ≤ (floorPhi (b - a) : ℤ) := by
  rw [← sub_pos, frac_sub_of_le hab.le, sub_pos, intCast_lt_mul_phi_iff (by omega)]

/-- An exact comparison using natural square roots and signed integer differences. -/
def fracLt (a b : ℕ) : Bool :=
  if a < b then decide ((floorPhi b : ℤ) - (floorPhi a : ℤ) ≤ (floorPhi (b - a) : ℤ))
  else if b < a then decide ((floorPhi (a - b) : ℤ) < (floorPhi a : ℤ) - (floorPhi b : ℤ))
  else false

theorem fracLt_spec (a b : ℕ) : fracLt a b = true ↔ fracPhi a < fracPhi b := by
  unfold fracLt
  split
  · rename_i hab
    exact decide_eq_true_iff.trans (frac_lt_iff_of_lt hab).symm
  · rename_i hab
    split
    · rename_i hba
      rw [decide_eq_true_iff, ← not_le, ← frac_lt_iff_of_lt hba]
      exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (frac_ne_of_lt hba).symm,
        fun h => not_lt_of_ge h.le⟩
    · have h : a = b := by omega
      subst b
      simp

/-- A computable rank obtained with the exact integer comparison. -/
def exactRank (N k : ℕ) : ℕ :=
  1 + (((List.range N).map Nat.succ).filter (fun a => fracLt a k)).length

theorem rank_eq_exactRank (N k : ℕ) : rank N k = exactRank N k := by
  unfold rank exactRank
  congr 1
  apply congrArg List.length
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, fracLt_spec]

theorem rank_402 : rank 1051 402 = 471 := by
  rw [rank_eq_exactRank]
  decide +kernel

theorem rank_1051 : rank 1051 1051 = 581 := by
  rw [rank_eq_exactRank]
  decide +kernel

theorem not_fib_sum_1453 : ¬ ∃ i j : ℕ, Nat.fib i + Nat.fib j = 1453 := by
  rintro ⟨i, j, h⟩
  have h17 : Nat.fib 17 = 1597 := by decide +kernel
  have index_lt {n : ℕ} (hn : Nat.fib n ≤ 1453) : n < 17 := by
    by_contra! hlarge
    have hmono := Nat.fib_mono hlarge
    omega
  have hi : i < 17 := index_lt (by omega)
  have hj : j < 17 := index_lt (by omega)
  have hfinite : ∀ a b : Fin 17, Nat.fib a.val + Nat.fib b.val ≠ 1453 := by
    decide +kernel
  exact hfinite ⟨i, hi⟩ ⟨j, hj⟩ h

theorem h357_false : ¬ H357 := by
  intro h
  have hpair : rank 1051 402 + rank 1051 1051 = 1051 + 1 := by
    rw [rank_402, rank_1051]
  exact not_fib_sum_1453
    (h 1051 402 1051 (by decide) (by decide) (by decide) (by decide) hpair)

end Kimberling

#print axioms Kimberling.floorPhi_spec
#print axioms Kimberling.fracPhi_injective
#print axioms Kimberling.fracLt_spec
#print axioms Kimberling.rank_eq_exactRank
#print axioms Kimberling.rank_402
#print axioms Kimberling.rank_1051
#print axioms Kimberling.not_fib_sum_1453
#print axioms Kimberling.h357_false
