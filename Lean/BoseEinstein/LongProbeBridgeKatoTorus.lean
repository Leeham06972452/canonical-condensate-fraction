import BoseEinstein.LongProbeBridgeKato
import BoseEinstein.FreePinnedPathLaw

/-!
# Kato estimate under the normalized torus bridge law

Each winding is bounded with the same constant, so normalizing the sum of
the winding weights preserves that constant.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere (CoordinatePaths ConfigurationPath coordinateBridge)
open OAI.HardSphere.Wiener (Time bridgeLaw)
open OAI.HardSphere.GaussianPacking OAI.HardSphere.Bridge
open scoped ENNReal

noncomputable section

def katoTorusProjection (L : SideLength) (x : Point) : Torus L := fun j ↦ (x j : AddCircle L.val)

theorem continuous_katoTorusProjection (L : SideLength) : Continuous (katoTorusProjection L) := by
  unfold katoTorusProjection
  fun_prop

/-- The action of a spatial field along the singleton path in physical time. -/
def katoTorusPathAction (L : SideLength) (t : ℝ) (f : Torus L → ℝ≥0∞)
    (γ : ConfigurationPath 1 L) : ℝ≥0∞ :=
  ENNReal.ofReal t * ∫⁻ s : Time, f (γ s 0)

theorem measurable_katoTorusPathAction (L : SideLength) (t : ℝ) {f : Torus L → ℝ≥0∞}
    (hf : Measurable f) : Measurable (katoTorusPathAction L t f) := by
  exact ((hf.comp (show Continuous (fun p : ConfigurationPath 1 L × Time ↦
    p.1 p.2 0) by fun_prop).measurable).lintegral_prod_right').const_mul _

private def katoSingletonNoiseIndex : Fin 3 ≃ OAI.HardSphere.Direction 1 where
  toFun j := (0, j)
  invFun j := j.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

private theorem katoSingletonNoise_preserving :
    MeasurePreserving (fun β : CoordinatePaths 1 ↦ fun j : Fin 3 ↦ β (0, j)) (coordinateBridge 1) law := by
  exact measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ bridgeLaw) katoSingletonNoiseIndex.symm

private theorem bridgeWeightAverage_katoTorusPathAction_le (L : SideLength) {t r K d : ℝ}
    (ht : 0 < t) (hT : t ≤ 4 * K ^ 2) (hr : 0 < r) (hK : 0 ≤ K) (hd : 2 < d)
    {f : Torus L → ℝ≥0∞} (hf : Measurable f) (B M : ℝ≥0∞) (hB : ∀ z, f z ≤ B)
    (hM : ∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ z in cube c δ, f (katoTorusProjection L z) ≤ M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d))
    (X : Configuration ⟨1, L⟩) (z : ConfigurationDisplacement ⟨1, L⟩) :
    bridgeWeightAverage ⟨1, L⟩ t (katoTorusPathAction L t f) X z ≤
      (B + bridgeKatoGaussianConstant * M) *
        ENNReal.ofReal (4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹)) := by
  let x : Point := fun j ↦ liftedCoordinate L (X 0 j)
  let y : Point := fun j ↦ x j + z (0, j)
  let F : Noise → ℝ≥0∞ := fun β ↦ ∫⁻ s : Time, f (katoTorusProjection L (leg t x y β s))
  have hF : Measurable F := by
    exact ((hf.comp (continuous_katoTorusProjection L).measurable).comp
      (continuous_eval.comp ((leg_continuous t x y).comp continuous_fst |>.prodMk continuous_snd)).measurable).lintegral_prod_right'
  have hpath (β : CoordinatePaths 1) (s : Time) :
      bridgeTrajectory ⟨1, L⟩ t ((z, β), X) s 0 =
        katoTorusProjection L (leg t x y (fun j ↦ β (0, j)) s) := by
    ext j
    have hx : (x j : AddCircle L.val) = X 0 j :=
      (AddCircle.equivIco L.val 0).symm_apply_apply (X 0 j)
    change X 0 j + (((s : ℝ) * z (0, j) + Real.sqrt (2 * t) * β (0, j) s : ℝ) : AddCircle L.val) =
      ((mean x y s j + Real.sqrt (2 * t) * β (0, j) s : ℝ) : AddCircle L.val)
    rw [← hx, ← AddCircle.coe_add]
    congr 1
    dsimp [mean, y]
    ring
  have hA : bridgeWeightAverage ⟨1, L⟩ t (katoTorusPathAction L t f) X z =
      ∫⁻ β : CoordinatePaths 1, ENNReal.ofReal t * F (fun j ↦ β (0, j)) ∂coordinateBridge 1 := by
    apply lintegral_congr
    intro β
    simp only [katoTorusPathAction, F, hpath]
  rw [hA]
  let H (β : CoordinatePaths 1) : Noise := fun j ↦ β (0, j)
  change (∫⁻ β, ENNReal.ofReal t * (F ∘ H) β ∂coordinateBridge 1) ≤ _
  rw [lintegral_const_mul _ (hF.comp katoSingletonNoise_preserving.measurable)]
  change ENNReal.ofReal t * (∫⁻ β, F (H β) ∂coordinateBridge 1) ≤ _
  rw [katoSingletonNoise_preserving.lintegral_comp hF]
  exact lintegral_bridge_leg_action_le ht hT hr hK hd x y
    (hf.comp (continuous_katoTorusProjection L).measurable) B M (fun w ↦ hB _) hM

/-- A uniformly bounded spatial field with sparse local mass has uniformly
small expected action under the normalized torus bridge. -/
theorem lintegral_freePinnedPathLaw_katoTorusPathAction_le (L : SideLength) {t r K d : ℝ}
    (ht : 0 < t) (hT : t ≤ 4 * K ^ 2) (hr : 0 < r) (hK : 0 ≤ K) (hd : 2 < d)
    {f : Torus L → ℝ≥0∞} (hf : Measurable f) (B M : ℝ≥0∞) (hB : ∀ z, f z ≤ B)
    (hM : ∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ z in cube c δ, f (katoTorusProjection L z) ≤ M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d))
    (e : LabelledEndpoints ⟨1, L⟩) :
    ∫⁻ γ, katoTorusPathAction L t f γ ∂freePinnedPathLaw ⟨1, L⟩ t e ≤
      (B + bridgeKatoGaussianConstant * M) *
        ENNReal.ofReal (4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹)) := by
  let b : Box := ⟨1, L⟩
  let C := (B + bridgeKatoGaussianConstant * M) * ENNReal.ofReal (4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹))
  let J := bridgeEndpointKernel b t (fun _ ↦ 1) e
  have hJ : 0 < J ∧ J ≠ ∞ := freeEndpointKernel_pos_ne_top b ht e
  have hKern : bridgeEndpointKernel b t (katoTorusPathAction L t f) e ≤ J * C := by
    have hJ' : J = ∑' n : Direction b → ℤ, displacementPDF b t (windingDisplacement b e n) := by
      simp only [J, bridgeEndpointKernel, bridgeWeightAverage, lintegral_const, measure_univ, mul_one]
    rw [hJ', ← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro n
    apply mul_le_mul_of_nonneg_left _ zero_le
    exact bridgeWeightAverage_katoTorusPathAction_le L ht hT hr hK hd hf B M hB hM e.1 _
  rw [lintegral_freePinnedPathLaw b t e (measurable_katoTorusPathAction L t hf), ENNReal.div_eq_inv_mul]
  change J⁻¹ * _ ≤ C
  exact (mul_le_mul_of_nonneg_left hKern zero_le).trans_eq (by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hJ.1.ne' hJ.2, one_mul])

end
end BoseEinstein
