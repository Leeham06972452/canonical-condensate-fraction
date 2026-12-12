import BoseEinstein.LocalCubeMeasure
import BoseEinstein.LocalNeumannForm
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Orthogonal Neumann modes and their energy on a closed cube
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- Product cosine modes normalized with respect to Lebesgue measure on the cube. -/
def normalizedLocalNeumannMode (o : Fin 3 → ℝ) (l : ℝ) (k : LocalNeumannIndex)
    (x : Fin 3 → ℝ) : ℝ :=
  ∏ j, normalizedLocalNeumannCosine (o j) l (k j) (x j)

private def localNeumannPartialFactor (o : Fin 3 → ℝ) (l : ℝ)
    (k : LocalNeumannIndex) (j i : Fin 3) (t : ℝ) : ℝ :=
  if i = j then deriv (normalizedLocalNeumannCosine (o i) l (k i)) t
  else normalizedLocalNeumannCosine (o i) l (k i) t

/-- A first partial derivative of a normalized cosine mode. -/
def normalizedLocalNeumannModePartial (o : Fin 3 → ℝ) (l : ℝ)
    (k : LocalNeumannIndex) (j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  ∏ i, localNeumannPartialFactor o l k j i (x i)

theorem deriv_normalizedLocalNeumannMode_coordinate (o : Fin 3 → ℝ) (l : ℝ)
    (k : LocalNeumannIndex) (j : Fin 3) (x : Fin 3 → ℝ) :
    deriv (fun t ↦ normalizedLocalNeumannMode o l k (Function.update x j t)) (x j) =
      normalizedLocalNeumannModePartial o l k j x := by
  let p := ∏ i ∈ Finset.univ.erase j, normalizedLocalNeumannCosine (o i) l (k i) (x i)
  have h (t : ℝ) : normalizedLocalNeumannMode o l k (Function.update x j t) =
      p * normalizedLocalNeumannCosine (o j) l (k j) t := by
    rw [normalizedLocalNeumannMode, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
      Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hD : DifferentiableAt ℝ (normalizedLocalNeumannCosine (o j) l (k j)) (x j) :=
    ((hasDerivAt_localNeumannCosine (o j) l (k j) (x j)).const_mul _).differentiableAt
  simp_rw [h]
  rw [deriv_const_mul p hD, normalizedLocalNeumannModePartial,
    ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
  simp only [localNeumannPartialFactor, ↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact (ite_eq_right (Finset.ne_of_mem_erase hi)).symm

theorem integral_localClosedCube_prod (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (f : Fin 3 → ℝ → ℝ) :
    (∫ x in localClosedCube o l, ∏ i, f i (x i)) =
      ∏ i, ∫ t in o i..(o i + l), f i t := by
  rw [localClosedCube, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hl), integral_Icc_eq_integral_Ioc]

theorem integral_normalizedLocalNeumannMode_mul (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l)
    (k q : LocalNeumannIndex) :
    (∫ x in localClosedCube o l, normalizedLocalNeumannMode o l k x *
        normalizedLocalNeumannMode o l q x) = if k = q then 1 else 0 := by
  simp only [normalizedLocalNeumannMode, ← Finset.prod_mul_distrib]
  rw [integral_localClosedCube_prod o hl.le (fun i t ↦ normalizedLocalNeumannCosine (o i) l (k i) t *
    normalizedLocalNeumannCosine (o i) l (q i) t)]
  simp_rw [integral_normalizedLocalNeumannCosine_mul _ hl]
  by_cases h : k = q
  · subst q
    simp only [↓reduceIte, Finset.prod_const_one]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (i := i) (Finset.mem_univ _) (ite_eq_right hi)

theorem integral_normalizedLocalNeumannModePartial_mul (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l)
    (k q : LocalNeumannIndex) (j : Fin 3) :
    (∫ x in localClosedCube o l, normalizedLocalNeumannModePartial o l k j x *
      normalizedLocalNeumannModePartial o l q j x) =
        if k = q then (Real.pi * (k j : ℝ) / l) ^ 2 else 0 := by
  simp only [normalizedLocalNeumannModePartial, ← Finset.prod_mul_distrib]
  rw [integral_localClosedCube_prod o hl.le (fun i t ↦
    localNeumannPartialFactor o l k j i t * localNeumannPartialFactor o l q j i t)]
  have h (i : Fin 3) :
      (∫ t in o i..(o i + l), localNeumannPartialFactor o l k j i t *
          localNeumannPartialFactor o l q j i t) =
        if k i = q i then (if i = j then (Real.pi * (k i : ℝ) / l) ^ 2 else 1) else 0 := by
    by_cases hi : i = j
    · simpa only [localNeumannPartialFactor, ite_eq_left hi] using
        integral_deriv_normalizedLocalNeumannCosine_mul (o i) hl (k i) (q i)
    · simpa only [localNeumannPartialFactor, ite_eq_right hi] using
        integral_normalizedLocalNeumannCosine_mul (o i) hl (k i) (q i)
  simp_rw [h]
  by_cases heq : k = q
  · subst q
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single j, ite_eq_left rfl]
    · intro i _ hi
      exact ite_eq_right hi
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 heq
    rw [ite_eq_right heq]
    exact Finset.prod_eq_zero (i := i) (Finset.mem_univ _) (ite_eq_right hi)

/-- The shifted Neumann form is diagonal on the normalized cube modes. -/
theorem normalizedLocalNeumannMode_shiftedEnergy (o : Fin 3 → ℝ) (c : ℝ)
    {l : ℝ} (hl : 0 < l) (k q : LocalNeumannIndex) :
    (∫ x in localClosedCube o l, normalizedLocalNeumannMode o l k x *
      normalizedLocalNeumannMode o l q x) +
      c * (∑ j : Fin 3, ∫ x in localClosedCube o l, normalizedLocalNeumannModePartial o l k j x *
        normalizedLocalNeumannModePartial o l q j x) =
      if k = q then localNeumannEnergy c l k else 0 := by
  simp_rw [integral_normalizedLocalNeumannMode_mul o hl,
    integral_normalizedLocalNeumannModePartial_mul o hl]
  by_cases h : k = q <;> simp [h, localNeumannEnergy, localNeumannKinetic]

end

end BoseEinstein

