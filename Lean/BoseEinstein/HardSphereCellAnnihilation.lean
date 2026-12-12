import BoseEinstein.HardSphereCellOccupation
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Local annihilation bound in the hard-sphere space

On a cell of diameter at most the core radius, Bose symmetry and hard-core
occupancy cancel the particle number in the squared annihilation norm.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ComplexConjugate ENNReal

noncomputable section

theorem enorm_integral_conj_mul_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : α → ℂ} (hf : Measurable f) (hg : Measurable g) :
    ‖∫ x, conj (f x) * g x ∂μ‖ₑ ^ 2
      ≤ (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  have hC := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hf.enorm.aemeasurable : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    (hg.enorm.aemeasurable : AEMeasurable (fun x ↦ ‖g x‖ₑ) μ)
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hC
  have hI := enorm_integral_le_lintegral_enorm (μ := μ) (fun x ↦ conj (f x) * g x)
  simp only [enorm_mul, RCLike.enorm_conj] at hI
  have hSq := pow_le_pow_left' (hI.trans hC) 2
  have hPow (z : ℝ≥0∞) : (z ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = z := by
    rw [← ENNReal.rpow_mul_natCast, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
  simpa only [mul_pow, hPow] using hSq

set_option maxHeartbeats 650000 in
/-- The annihilation map smeared by a one-particle wave on a small hard-core cell
has squared norm bounded by the squared norm of that wave restricted to the cell. -/
theorem hardSphereL2_cell_annihilation_sq_le (b : Box) (root : Fin b.particles)
    {a : ℝ} {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    (hDiam : ∀ x ∈ Q, ∀ y ∈ Q, torusDistance b.side x y ≤ a)
    (f : Lp ℂ 2 (volume : Measure (Torus b.side))) (ψ : HardSphereL2 b a) :
    (b.particles : ℝ≥0∞) * (∫⁻ Y : BathConfiguration b root,
      ‖∫ x in Q, conj (f x) * ψ.val.val ((splitRootConfiguration b root).symm (x, Y))‖ₑ ^ 2)
      ≤ (∫⁻ x in Q, ‖f x‖ₑ ^ 2) * ∫⁻ X, ‖ψ.val.val X‖ₑ ^ 2 := by
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure (BathConfiguration b root))
  let e := splitRootConfiguration b root
  let g := ψ.val.val
  let F (p : Torus b.side × BathConfiguration b root) := g (e.symm p)
  let M := ∫⁻ x in Q, ‖f x‖ₑ ^ 2 ∂μ
  let H (Y : BathConfiguration b root) := ∫⁻ x in Q, ‖F (x, Y)‖ₑ ^ 2 ∂μ
  have hf : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hF : Measurable F := (Lp.stronglyMeasurable g).measurable.comp e.symm.measurable
  have hF₂ : Measurable (fun p ↦ ‖F p‖ₑ ^ 2) := hF.enorm.pow_const 2
  have hH : Measurable H := hF₂.lintegral_prod_left' (μ := μ.restrict Q)
  have hp (Y : BathConfiguration b root) :
      ‖∫ x in Q, conj (f x) * F (x, Y) ∂μ‖ₑ ^ 2 ≤ M * H Y :=
    enorm_integral_conj_mul_sq_le (μ.restrict Q) hf (hF.comp measurable_prodMk_right)
  have hTonelli :
      (∫⁻ Y, H Y ∂ν) = ∫⁻ p in Q ×ˢ (Set.univ : Set (BathConfiguration b root)),
        ‖F p‖ₑ ^ 2 ∂μ.prod ν := by
    rw [setLIntegral_prod_symm _ hF₂.aemeasurable, Measure.restrict_univ]
  have hReindex :
      (∫⁻ p in Q ×ˢ (Set.univ : Set (BathConfiguration b root)),
        ‖F p‖ₑ ^ 2 ∂μ.prod ν) =
        ∫⁻ X in (fun X : Configuration b ↦ X root) ⁻¹' Q, ‖g X‖ₑ ^ 2 := by
    have hPre : e ⁻¹' (Q ×ˢ (Set.univ : Set (BathConfiguration b root))) =
        (fun X : Configuration b ↦ X root) ⁻¹' Q := by
      ext X
      change (e X).1 ∈ Q ∧ (e X).2 ∈ Set.univ ↔ X root ∈ Q
      simp only [e, splitRootConfiguration_fst, mem_univ, and_true]
    have h := ((measurePreserving_splitRootConfiguration b root).setLIntegral_comp_preimage
      (hQ.prod (MeasurableSet.univ : MeasurableSet (Set.univ : Set (BathConfiguration b root)))) hF₂).symm
    rw [← hPre]
    simpa only [e, F, MeasurableEquiv.symm_apply_apply] using h
  change (b.particles : ℝ≥0∞) *
    (∫⁻ Y : BathConfiguration b root, ‖∫ x in Q, conj (f x) * F (x, Y) ∂μ‖ₑ ^ 2 ∂ν) ≤
    M * ∫⁻ X, ‖g X‖ₑ ^ 2
  calc
    _ ≤ (b.particles : ℝ≥0∞) * (∫⁻ Y, M * H Y ∂ν) :=
      mul_le_mul_of_nonneg_left (lintegral_mono hp) zero_le
    _ = M * ((b.particles : ℝ≥0∞) *
        ∫⁻ X in (fun X : Configuration b ↦ X root) ⁻¹' Q, ‖g X‖ₑ ^ 2) := by
      rw [lintegral_const_mul _ hH, hTonelli, hReindex, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hardSphereL2_cell_root_mass_le b root hQ hDiam ψ) zero_le

end
end BoseEinstein
