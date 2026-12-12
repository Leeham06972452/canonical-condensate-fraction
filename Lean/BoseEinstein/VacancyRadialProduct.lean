import BoseEinstein.VacancyRadialCutoff
import BoseEinstein.VacancyProductCutoff
import BoseEinstein.SmoothHardSphereLocalization

/-!
# Configuration-space vacancy cutoffs

The derivatives of the many-particle product are the one-particle
derivatives times the other factors. This makes radial vacancy
localization available on the hard-sphere form domain.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The vacancy cutoff for the complete configuration at one site. -/
def radialVacancyProduct (b : Box) (a : ℝ) (z : Torus b.side) : Configuration b → ℝ :=
  vacancyProductCutoff b (torusVacancyCutoff b.side a z)

/-- The derivative in one coordinate of one particle in the product. -/
def radialVacancyProductPartial (b : Box) (a : ℝ) (z : Torus b.side) (p : Direction b)
    (X : Configuration b) : ℝ :=
  torusVacancyPartial b.side a z p.2 (X p.1) *
    ∏ i ∈ Finset.univ.erase p.1, torusVacancyCutoff b.side a z (X i)

theorem radialVacancyProduct_memLp (b : Box) (a : ℝ) (z : Torus b.side) :
    MemLp (fun X ↦ (radialVacancyProduct b a z X : ℂ)) ∞ volume :=
  vacancyProductCutoff_memLp b (continuous_torusVacancyCutoff b.side a z).measurable
    (torusVacancyCutoff_mem_Icc b.side a z)

theorem contDiff_radialVacancyProduct_lift (b : Box) {a : ℝ} (ha : 0 < a)
    (hL : 6 * a < b.side.val) (z : Torus b.side) :
    ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦
      (radialVacancyProduct b a z (projectConfiguration b X) : ℂ)) := by
  simp only [radialVacancyProduct, vacancyProductCutoff, Complex.ofReal_prod]
  apply contDiff_prod
  intro i _
  let P : LiftedConfiguration b →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj i
  exact (contDiff_torusVacancyCutoff_lift b.side ha hL z).comp P.contDiff

theorem radialVacancyProduct_relabel (b : Box) (a : ℝ) (z : Torus b.side)
    (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    radialVacancyProduct b a z (relabelConfiguration b σ X) = radialVacancyProduct b a z X := by
  simp only [radialVacancyProduct, vacancyProductCutoff, relabelConfiguration_apply]
  exact Equiv.prod_comp σ (fun i ↦ torusVacancyCutoff b.side a z (X i))

set_option maxHeartbeats 850000 in
theorem coordinateDerivative_radialVacancyProduct (b : Box) {a : ℝ} (ha : 0 < a)
    (hL : 6 * a < b.side.val) (z : Torus b.side) (p : Direction b) (X : Configuration b) :
    coordinateDerivative b (fun Y ↦ (radialVacancyProduct b a z Y : ℂ)) p X =
      (radialVacancyProductPartial b a z p X : ℂ) := by
  let Y := liftConfiguration b X
  let e : LiftedConfiguration b := Pi.single p.1 (Pi.single p.2 1)
  let A (t : ℝ) := Y + t • e
  let F (Z : LiftedConfiguration b) : ℂ := radialVacancyProduct b a z (projectConfiguration b Z)
  let c := torusVacancyCutoff b.side a z
  let P := ∏ i ∈ Finset.univ.erase p.1, c (X i)
  let u (t : ℝ) := c (X p.1 + fun j ↦ (((t • (Pi.single p.2 1 : Fin 3 → ℝ)) j : ℝ) : AddCircle b.side.val))
  have hA : HasDerivAt A e (0 : ℝ) := by
    simpa only [A, one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add Y)
  have hA₀ : A 0 = Y := by simp only [A, zero_smul, add_zero]
  have hF₀ := contDiff_radialVacancyProduct_lift b ha hL z
  have hF := ((hF₀.differentiable (by simp) (A 0)).hasFDerivAt).comp_hasDerivAt 0 hA
  have hD := (hasDerivAt_torusVacancyCutoff b.side ha hL z (X p.1) p.2).mul_const P
  have hOf := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hD
  have hEq : (fun t ↦ F (A t)) = fun t ↦ (↑(u t * P) : ℂ) := by
    funext t
    have hProj (i : Fin b.particles) (j : Fin 3) : projectConfiguration b (A t) i j =
        X i j + ((t * e i j : ℝ) : AddCircle b.side.val) := by
      have h := congrFun (congrFun (project_liftConfiguration b X) i) j
      change (Y i j : AddCircle b.side.val) = X i j at h
      change ((Y i j + t * e i j : ℝ) : AddCircle b.side.val) = _
      rw [AddCircle.coe_add, h]
    have hSame : projectConfiguration b (A t) p.1 =
        X p.1 + fun j ↦ (((t • (Pi.single p.2 1 : Fin 3 → ℝ)) j : ℝ) : AddCircle b.side.val) := by
      funext j
      rw [hProj]
      simp only [e, Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hOther (i : Fin b.particles) (hi : i ≠ p.1) : projectConfiguration b (A t) i = X i := by
      funext j
      rw [hProj]
      simp only [e, Pi.single_eq_of_ne hi, Pi.zero_apply, mul_zero, AddCircle.coe_zero, add_zero]
    have hProd : (∏ i ∈ Finset.univ.erase p.1, c (projectConfiguration b (A t) i)) = P :=
      Finset.prod_congr rfl fun i hi ↦ congrArg c (hOther i (Finset.mem_erase.mp hi).1)
    change (↑(∏ i, c (projectConfiguration b (A t) i)) : ℂ) = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p.1), hProd, hSame, mul_comm]
  change HasDerivAt (fun t ↦ F (A t)) (fderiv ℝ F (A 0) e) 0 at hF
  rw [hEq, hA₀] at hF
  change HasDerivAt (fun t ↦ (↑(u t * P) : ℂ)) (radialVacancyProductPartial b a z p X : ℂ) 0 at hOf
  exact hF.unique hOf

theorem measurable_radialVacancyProductPartial (b : Box) {a : ℝ} (ha : 0 < a) (hL : 6 * a < b.side.val)
    (z : Torus b.side) (p : Direction b) : Measurable (radialVacancyProductPartial b a z p) :=
  ((measurable_torusVacancyPartial b.side ha hL z p.2).comp (measurable_pi_apply p.1)).mul
    (Finset.measurable_fun_prod _ (fun i _ ↦ (continuous_torusVacancyCutoff b.side a z).measurable.comp
      (measurable_pi_apply i)))

theorem radialVacancyProductPartial_memLp (b : Box) {a : ℝ} (ha : 0 < a) (hL : 6 * a < b.side.val)
    (z : Torus b.side) (p : Direction b) :
    MemLp (fun X ↦ (radialVacancyProductPartial b a z p X : ℂ)) ∞ volume := by
  obtain ⟨C, _, hC⟩ := exists_torusVacancyPartial_le
  refine memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
    (measurable_radialVacancyProductPartial b ha hL z p)).aestronglyMeasurable (C / a) ?_
  exact Eventually.of_forall fun X ↦ by
    change ‖(radialVacancyProductPartial b a z p X : ℂ)‖ ≤ C / a
    rw [Complex.norm_real, Real.norm_eq_abs, radialVacancyProductPartial, abs_mul]
    have hBound (i : Fin b.particles) := torusVacancyCutoff_mem_Icc b.side a z (X i)
    rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ ↦ (hBound i).1))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun i _ ↦ (hBound i).1)
      (fun i _ ↦ (hBound i).2))).trans (hC b.side ha hL z (X p.1) p.2)

/-- A radial product cutoff is supported in the configurations away
from the closed two-core-radius ball. -/
theorem tsupport_radialVacancyProduct_subset (b : Box) {a : ℝ} (ha : 0 < a) (z : Torus b.side) :
    tsupport (radialVacancyProduct b a z) ⊆ {X | ∀ i, 2 * a < torusDistance b.side (X i) z} := by
  let S : Set (Configuration b) := ⋂ i : Fin b.particles, {X | 9 * a / 4 ≤ torusDistance b.side (X i) z}
  have hS : IsClosed S := isClosed_iInter fun i ↦
    isClosed_le continuous_const ((continuous_torusDistance_right b.side z).comp (continuous_apply i))
  have hSub : Function.support (radialVacancyProduct b a z) ⊆ S := by
    intro X hX
    apply mem_iInter.mpr
    intro i
    change 9 * a / 4 ≤ torusDistance b.side (X i) z
    apply le_of_not_gt
    intro h
    apply hX
    exact Finset.prod_eq_zero (Finset.mem_univ i) (torusVacancyCutoff_eq_zero b.side ha h.le)
  intro X hX i
  have h := mem_iInter.mp (closure_minimal hSub hS hX) i
  change 9 * a / 4 ≤ torusDistance b.side (X i) z at h
  linarith

/-- The localized eigenvector's quadratic energy. -/
theorem radialVacancyProduct_eigenEnergy (b : Box) (a : {a : ℝ // 0 < a})
    (hL : 6 * a.val < b.side.val) (i : HardSphereEigenIndex b a) (z : Torus b.side) :
    let u := hilbertJetEquiv b (hardSphereEigenform b a i).val
    let U := multiplyFormJet b (radialVacancyProduct b a.val z) (radialVacancyProduct_memLp b a.val z)
      (radialVacancyProductPartial b a.val z) (radialVacancyProductPartial_memLp b a.property hL z) u
    quadraticEnergy b (.hardSphere a) U = hardSphereEigenenergy b a i * ‖U.1‖ ^ 2 +
      ∑ p : Direction b, ‖boundedRealMultiplication (radialVacancyProductPartial b a.val z p)
        (radialVacancyProductPartial_memLp b a.property hL z p) u.1‖ ^ 2 :=
  hardSphereEigenform_smoothCutoff_energy_eq b a i _ _ _ _
    (contDiff_radialVacancyProduct_lift b a.property hL z)
    (coordinateDerivative_radialVacancyProduct b a.property hL z) (radialVacancyProduct_relabel b a.val z)

end
end BoseEinstein
