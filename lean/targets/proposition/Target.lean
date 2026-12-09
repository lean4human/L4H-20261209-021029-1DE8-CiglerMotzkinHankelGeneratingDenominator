import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Basic

open Polynomial
open scoped BigOperators

/-- Coefficient ring in the horizontal step weight `t`. -/
abbrev CiglerHankelGeneratingDenominator.Coeff := ℤ[X]

open CiglerHankelGeneratingDenominator

/-- The weight of Motzkin paths of length `n` ending at height `k`. -/
noncomputable def CiglerHankelGeneratingDenominator.motzkin : ℕ → ℕ → Coeff
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
      (if k = 0 then 0 else motzkin n (k - 1)) + X * motzkin n k + motzkin n (k + 1)

/-- The size-`n` Hankel determinant of the height-zero column shifted by `m`. -/
noncomputable def CiglerHankelGeneratingDenominator.hankelDet (m n : ℕ) : Coeff :=
  (Matrix.of fun i j : Fin n => motzkin (m + i + j) 0).det

noncomputable def CiglerHankelGeneratingDenominator.lucas : ℕ → Coeff
  | 0 => 2
  | 1 => X
  | r + 2 => X * lucas (r + 1) - lucas r

/-- The Lucas factor `A_r(x,t)` of equation (1.19). -/
noncomputable def CiglerHankelGeneratingDenominator.factorA (r : ℕ) : Coeff[X] :=
  if r = 0 then 1 - X else 1 - C (lucas r) * X + X ^ 2

noncomputable def CiglerHankelGeneratingDenominator.denominator (m : ℕ) : Coeff[X] :=
  ∏ j ∈ Finset.range (m / 2 + 1), factorA (m - 2 * j) ^ m.choose j

/-- Cigler's Theorem 1.1, equation (1.20), in `ℤ[t]⟦x⟧`. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 0 < m → ∃ R : Coeff[X],
    (R : PowerSeries Coeff) = (denominator m : PowerSeries Coeff) * PowerSeries.mk (hankelDet m)
