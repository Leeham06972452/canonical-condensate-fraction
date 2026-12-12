import BoseEinstein.OpenArmLiftedPinnedKernel
import BoseEinstein.DeletionTransportTerminalArmBath

/-! # Selecting the centered winding in the actual tagged lifted law -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

private def singletonNoiseIndex : Fin 3 ≃ Fin 1 × Fin 3 where
  toFun j := (0, j)
  invFun j := j.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

private theorem singletonNoise_preserving :
    MeasurePreserving (fun β : CoordinatePaths 1 ↦ fun j : Fin 3 ↦ β (0, j))
      (coordinateBridge 1) Bridge.law :=
  measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ bridgeLaw) singletonNoiseIndex.symm

set_option maxHeartbeats 1200000 in
/-- The chosen lift contributes exactly one winding term of the
unnormalized endpoint mass, even for tests on tagged Euclidean lifts. -/
theorem openArmTaggedLiftedPinnedKernel_directContribution_le {B : Type*} [MeasurableSpace B]
    (tag : B) (L : SideLength) {t : ℝ} (ht : 0 < t)
    (p : LabelledEndpoints ⟨1, L⟩) (x : Point) (hx : localTorusPositionProject L x = p.2 0)
    {w : OpenArmPhysicalArm B → ℝ≥0∞} (hw : Measurable w) :
    let a := localTorusPositionLift L (p.1 0)
    deletionArmDirectGaussian t (fun j ↦ x j - a j) * (∫⁻ β, w (tag, a, x, β) ∂Bridge.law) ≤
      freeTorusHeatKernel L t (p.1 0) (p.2 0) *
        ∫⁻ s, w s ∂openArmTaggedLiftedPinnedKernel tag L ht p := by
  intro a
  let b : Box := ⟨1, L⟩
  let d : ConfigurationDisplacement b := fun j ↦ x j.2 - a j.2
  have hd : displaceConfiguration b p.1 d = p.2 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change p.1 0 j + ((x j - a j : ℝ) : AddCircle L.val) = p.2 0 j
    rw [AddCircle.coe_sub, show (a j : AddCircle L.val) = p.1 0 j from project_liftedCoordinate L _]
    rw [add_comm, sub_add_cancel]
    exact congrFun hx j
  obtain ⟨n, hn, _⟩ := existsUnique_windingDisplacement b p d hd
  let H := bridgeEndpointKernel b t (fun _ ↦ 1) p
  let W (s : LoopBranch b) := w (tag, openArmLiftedPinnedSample L p s)
  let M (s : LoopBranch b) := freeLoopBranchWeight b t p s
  have hW : Measurable W := hw.comp (measurable_const.prodMk (measurable_openArmLiftedPinnedSample_at L p))
  have hP : Measurable (fun a : OpenArmPinnedSample ↦ w (tag, a)) :=
    hw.comp (measurable_prodMk_left (x := tag))
  have hM : Measurable M := (measurable_of_countable
    (fun n : Direction b → ℤ ↦ displacementPDF b t (windingDisplacement b p n))).comp measurable_fst
  have hH := freeEndpointKernel_pos_ne_top b ht p
  have hHeat : freeTorusHeatKernel L t (p.1 0) (p.2 0) = H := by
    simp only [H, bridgeEndpointKernel_const_one_eq_prod, b, Fin.prod_univ_one]
  rw [hHeat, openArmTaggedLiftedPinnedKernel,
    Kernel.map_apply _ measurable_prodMk_left, lintegral_map hw measurable_prodMk_left,
    openArmLiftedPinnedKernel_apply, lintegral_map hP (measurable_openArmLiftedPinnedSample_at L p),
    openArmPinnedWindingKernel_apply, lintegral_smul_measure, smul_eq_mul]
  change _ ≤ H * (H⁻¹ * ∫⁻ s, W s ∂(loopBranchReference b).withDensity M)
  rw [← mul_assoc, ENNReal.mul_inv_cancel hH.1.ne' hH.2, one_mul,
    lintegral_withDensity_eq_lintegral_mul _ hM hW, lintegral_prod _ (hM.mul hW).aemeasurable, lintegral_count]
  refine le_trans ?_ (ENNReal.le_tsum n)
  have hD : displacementPDF b t d = deletionArmDirectGaussian t (fun j ↦ x j - a j) := by
    change (∏ j : Fin 1 × Fin 3, gaussianPDF 0 (2 * t).toNNReal (x j.2 - a j.2)) = _
    rw [Fintype.prod_prod_type, Fin.prod_univ_one]
    rfl
  have hExact (β : CoordinatePaths 1) :
      openArmLiftedPinnedSample L p (n, β) = (a, x, fun j ↦ β (0, j)) := by
    change (a, a + (fun j ↦ windingDisplacement b p n (0, j)), fun j ↦ β (0, j)) = _
    rw [hn]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    change a j + (x j - a j) = x j
    rw [add_comm, sub_add_cancel]
  have hwβ : Measurable (fun β : Bridge.Noise ↦ w (tag, a, x, β)) :=
    hw.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  change _ ≤ ∫⁻ β : CoordinatePaths 1, displacementPDF b t (windingDisplacement b p n) *
    w (tag, openArmLiftedPinnedSample L p (n, β)) ∂coordinateBridge 1
  simp_rw [hn, hD, hExact]
  have hReindex : Measurable (fun β : CoordinatePaths 1 ↦ w (tag, a, x, fun j ↦ β (0, j))) :=
    hwβ.comp singletonNoise_preserving.measurable
  rw [lintegral_const_mul _ hReindex,
    ← lintegral_map hwβ singletonNoise_preserving.measurable, singletonNoise_preserving.map_eq]

end
end BoseEinstein
