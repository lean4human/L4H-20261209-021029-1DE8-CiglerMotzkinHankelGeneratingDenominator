-- trureturing-ref: 63185f022feaf2e0fd83ec4ad53ca657f4ea77f2
import Target
import D5.S3.Combinatorics.MotzkinHankel.CiglerMotzkinHankel
import D5.S3.Combinatorics.MotzkinHankel.CiglerMotzkinColumnDefs
import Mathlib.Data.Nat.Choose.Vandermonde

open Polynomial
open scoped BigOperators
open CiglerHankelGeneratingDenominator
open D5.S3.Combinatorics.MotzkinHankel

private noncomputable def specialize : CiglerMotzkinHankelDefs.Base →+* Coeff :=
  CiglerMotzkinColumnDefs.specialize.toRingHom

private theorem specialize_tVar : specialize CiglerMotzkinHankelDefs.tVar = (X : Coeff) := by
  simp [specialize, CiglerMotzkinColumnDefs.specialize, CiglerMotzkinHankelDefs.tVar]

private theorem specialize_sVar : specialize CiglerMotzkinHankelDefs.sVar = (X : Coeff) := by
  simp [specialize, CiglerMotzkinColumnDefs.specialize, CiglerMotzkinHankelDefs.sVar]

private theorem specialize_motzkin (n k : ℕ) :
    specialize (CiglerMotzkinHankelDefs.motzkin n k) = motzkin n k := by
  induction n generalizing k with
  | zero => by_cases h : k = 0 <;> simp [CiglerMotzkinHankelDefs.motzkin, motzkin, h]
  | succ n ih =>
      by_cases h : k = 0 <;>
        simp [CiglerMotzkinHankelDefs.motzkin, motzkin, h, ih,
          specialize_tVar, specialize_sVar]

private theorem specialize_lucas (r : ℕ) :
    specialize (CiglerMotzkinHankelDefs.lucas r) = lucas r := by
  induction r using Nat.twoStepInduction with
  | zero => simpa only [CiglerMotzkinHankelDefs.lucas, lucas] using map_ofNat specialize 2
  | one => exact specialize_tVar
  | more r ih₀ ih₁ =>
      simp only [CiglerMotzkinHankelDefs.lucas, lucas, map_sub, map_mul, specialize_tVar, ih₀, ih₁]

private theorem specialize_factor (r : ℕ) :
    Polynomial.map specialize (CiglerMotzkinHankelDefs.factorA r) = factorA r := by
  by_cases h : r = 0 <;>
    simp [CiglerMotzkinHankelDefs.factorA, factorA, h, specialize_lucas]

/-- Among the `j`-subsets, count one fixed subset and its one-element exchanges. -/
private theorem exponent_le (m j : ℕ) (hj : j ≤ m) :
    1 + j * (m - j) ≤ m.choose j := by
  by_cases h : j = 0
  · simp [h]
  have hsplit : m - j + j = m := Nat.sub_add_cancel hj
  let f : ℕ × ℕ → ℕ := fun p => (m - j).choose p.1 * j.choose p.2
  have hsum : m.choose j = ∑ p ∈ Finset.antidiagonal j, f p := by
    simpa only [hsplit, f] using Nat.add_choose_eq (m - j) j j
  have hsubset : ({(0, j), (1, j - 1)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal j := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simp [Finset.mem_antidiagonal]
    · exact Finset.mem_antidiagonal.mpr (by omega)
  have heq : j.choose (j - 1) = j := by
    rw [Nat.choose_symm (by omega : 1 ≤ j), Nat.choose_one_right]
  have hcount : (∑ p ∈ ({(0, j), (1, j - 1)} : Finset (ℕ × ℕ)), f p) =
      1 + j * (m - j) := by
    simp [f, heq, Nat.mul_comm]
  rw [hsum, ← hcount]
  exact Finset.sum_le_sum_of_subset hsubset

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  obtain ⟨R, hR, _⟩ := CiglerMotzkinHankel.result m hm
  have hseries : PowerSeries.map specialize
      (PowerSeries.mk (CiglerMotzkinHankelDefs.hankelDet m)) =
      PowerSeries.mk (hankelDet m) := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, CiglerMotzkinHankelDefs.hankelDet,
      hankelDet, RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    exact specialize_motzkin _ _
  let Q : Coeff[X] := ∏ j ∈ Finset.range (m / 2 + 1),
    factorA (m - 2 * j) ^ (1 + j * (m - j))
  have hQ : Polynomial.map specialize (CiglerMotzkinHankelDefs.denominator m) = Q := by
    change Polynomial.mapRingHom specialize (CiglerMotzkinHankelDefs.denominator m) = Q
    unfold CiglerMotzkinHankelDefs.denominator Q
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [map_pow]
    exact congrArg (· ^ (1 + j * (m - j))) (specialize_factor (m - 2 * j))
  have hspecialized : (Polynomial.map specialize R : PowerSeries Coeff) =
      (Q : PowerSeries Coeff) * PowerSeries.mk (hankelDet m) := by
    simpa only [map_mul, ← Polynomial.polynomial_map_coe, hseries, hQ] using
      congrArg (PowerSeries.map specialize) hR
  let E : Coeff[X] := ∏ j ∈ Finset.range (m / 2 + 1),
    factorA (m - 2 * j) ^ (m.choose j - (1 + j * (m - j)))
  have hfactor : denominator m = E * Q := by
    dsimp only [denominator, E, Q]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hjm : j ≤ m := by
      have hlt := Finset.mem_range.mp hj
      omega
    rw [← pow_add, Nat.sub_add_cancel (exponent_le m j hjm)]
  refine ⟨E * Polynomial.map specialize R, ?_⟩
  rw [hfactor, Polynomial.coe_mul, Polynomial.coe_mul, hspecialized, mul_assoc]
