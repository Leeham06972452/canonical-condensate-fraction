import BoseEinstein.IdealAnnulusDirichletModes
import BoseEinstein.IdealAnnulusDirichletSines
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dirichlet modes in a three-dimensional cell

The product sine waves give an orthonormal family on a cube, and their
gradient overlaps give the Dirichlet lattice kinetic energies.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators Interval

noncomputable section

/-- The open cell in its local Euclidean coordinates. -/
def dirichletCell (L : SideLength) : Set (Fin 3 → ℝ) :=
  univ.pi (fun _ ↦ Ioo 0 L.val)

/-- The one-particle Dirichlet wave in three coordinates. -/
def dirichletCellWave (L : SideLength) (k : Mode) (x : Fin 3 → ℝ) : ℝ :=
  ∏ j, dirichletSineWave L (k j) (x j)

private def dirichletCellWaveFactor (L : SideLength) (k : Mode) (j i : Fin 3) (x : ℝ) : ℝ :=
  if i = j then deriv (dirichletSineWave L (k i)) x else dirichletSineWave L (k i) x

/-- The partial derivative of the product sine wave in one coordinate. -/
def dirichletCellWavePartial (L : SideLength) (k : Mode) (j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  ∏ i, dirichletCellWaveFactor L k j i (x i)

private theorem integral_dirichletCell_prod (L : SideLength) (f : Fin 3 → ℝ → ℝ) :
    (∫ x in dirichletCell L, ∏ i, f i (x i)) = ∏ i, ∫ x in 0..L.val, f i x := by
  unfold dirichletCell
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [intervalIntegral.integral_of_le L.property.le, integral_Ioc_eq_integral_Ioo]

theorem integral_dirichletCellWave_mul (L : SideLength) {k l : Mode}
    (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i) :
    (∫ x in dirichletCell L, dirichletCellWave L k x * dirichletCellWave L l x) =
      if k = l then 1 else 0 := by
  simp only [dirichletCellWave, ← Finset.prod_mul_distrib]
  rw [integral_dirichletCell_prod L (fun i y ↦ dirichletSineWave L (k i) y * dirichletSineWave L (l i) y)]
  simp_rw [integral_dirichletSineWave_mul L (hk _) (hl _)]
  by_cases h : k = l
  · subst l
    simp only [↓reduceIte, Finset.prod_const_one]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (i := i) (Finset.mem_univ _) (ite_eq_right hi)

theorem dirichletCellWave_fderiv_apply (L : SideLength) (k : Mode) (j : Fin 3) (x : Fin 3 → ℝ) :
    fderiv ℝ (dirichletCellWave L k) x (Pi.single j 1) = dirichletCellWavePartial L k j x := by
  let P (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let g (i : Fin 3) (x : Fin 3 → ℝ) := dirichletSineWave L (k i) (x i)
  let g' (i : Fin 3) := (ContinuousLinearMap.toSpanSingleton ℝ (deriv (dirichletSineWave L (k i)) (x i))).comp (P i)
  have hg (i : Fin 3) : HasFDerivAt (g i) (g' i) x := by
    change HasFDerivAt (dirichletSineWave L (k i) ∘ P i) (g' i) x
    exact ((hasDerivAt_dirichletSineWave L (k i) (x i)).differentiableAt.hasDerivAt.hasFDerivAt).comp
      x (P i).hasFDerivAt
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ ↦ hg i)
  change fderiv ℝ (fun x ↦ ∏ i, g i x) x _ = _
  rw [h.fderiv, sum_apply]
  have hg' (i : Fin 3) : g' i (Pi.single j 1) =
      (Pi.single (M := fun _ : Fin 3 ↦ ℝ) j (1 : ℝ)) i * deriv (dirichletSineWave L (k i)) (x i) := by
    simp [g', P]
  have hmain : (∑ i : Fin 3, ((∏ l ∈ Finset.univ.erase i, g l x) • g' i) (Pi.single j 1)) =
      (∏ l ∈ Finset.univ.erase j, g l x) *
        deriv (dirichletSineWave L (k j)) (x j) := by
    rw [Finset.sum_eq_single j]
    · rw [smul_apply, hg', Pi.single_eq_same, one_mul, smul_eq_mul]
    · intro i _ hi
      rw [smul_apply, hg', Pi.single_eq_of_ne hi, zero_mul, smul_zero]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  rw [hmain, mul_comm, dirichletCellWavePartial,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [dirichletCellWaveFactor, ↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact (ite_eq_right (Finset.mem_erase.1 hi).1).symm

theorem integral_dirichletCellWavePartial_mul (L : SideLength) {k l : Mode}
    (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i) (j : Fin 3) :
    (∫ x in dirichletCell L, dirichletCellWavePartial L k j x * dirichletCellWavePartial L l j x) =
      if k = l then dirichletFrequency L (k j) ^ 2 else 0 := by
  simp only [dirichletCellWavePartial, ← Finset.prod_mul_distrib]
  rw [integral_dirichletCell_prod L (fun i y ↦ dirichletCellWaveFactor L k j i y * dirichletCellWaveFactor L l j i y)]
  have h (i : Fin 3) :
      (∫ x in 0..L.val, dirichletCellWaveFactor L k j i x * dirichletCellWaveFactor L l j i x) =
        if k i = l i then (if i = j then dirichletFrequency L (k i) ^ 2 else 1) else 0 := by
    by_cases hi : i = j
    · simpa only [dirichletCellWaveFactor, ite_eq_left hi] using
        integral_deriv_dirichletSineWave_mul L (hk i) (hl i)
    · simpa only [dirichletCellWaveFactor, ite_eq_right hi] using
        integral_dirichletSineWave_mul L (hk i) (hl i)
  simp_rw [h]
  by_cases heq : k = l
  · subst l
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single j, ite_eq_left rfl]
    · intro i _ hi
      exact ite_eq_right hi
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 heq
    rw [ite_eq_right heq]
    exact Finset.prod_eq_zero (i := i) (Finset.mem_univ _) (ite_eq_right hi)

/-- The sum of the one-coordinate frequencies squared is the kinetic
energy of the three-dimensional sine mode. -/
theorem sum_dirichletFrequency_sq (L : SideLength) (k : Mode) :
    (∑ j : Fin 3, dirichletFrequency L (k j) ^ 2) = dirichletMomentumNorm L k ^ 2 := by
  unfold dirichletMomentumNorm momentumEuclideanNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro j _
  unfold dirichletFrequency momentumGridPoint
  ring

end
end BoseEinstein
