import BoseEinstein.ShortProbeSparseKatoExponential
import BoseEinstein.ShortCycleOccupationTorus
import BoseEinstein.ConfinementGeometry

/-! Reroot the full-duration weighted free diagonal torus bridge at any phase. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Both singleton endpoints pinned at the same physical torus position. -/
def shortProbeDiagonalEndpoints (L : SideLength) (x : Torus L) : LabelledEndpoints (⟨1, L⟩ : Box) :=
  (fun _ ↦ x, fun _ ↦ x)

private theorem shortProbeDiagonalEndpoints_winding (L : SideLength) (x : Torus L)
    (n : Direction (⟨1, L⟩ : Box) → ℤ) :
    windingDisplacement ⟨1, L⟩ (shortProbeDiagonalEndpoints L x) n = fun j ↦ (n j : ℝ) * L.val := by
  funext i
  have hZero : liftedCoordinate L 0 = 0 := by
    simpa only [AddCircle.coe_zero] using
      (liftedCoordinate_project_of_mem_Ico L (show (0 : ℝ) ∈ Ico 0 L.val from ⟨le_rfl, L.property⟩))
  unfold windingDisplacement shortProbeDiagonalEndpoints
  simp [hZero]

private theorem endpointKernel_shortProbeDiagonalEndpoints (L : SideLength) (t : ℝ) (x : Torus L) :
    bridgeEndpointKernel ⟨1, L⟩ t (fun _ ↦ 1) (shortProbeDiagonalEndpoints L x) = freeTorusHeatKernel L t 0 0 := by
  rw [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one]
  simp [shortProbeDiagonalEndpoints, freeTorusHeatKernel]

set_option maxHeartbeats 1200000 in
/-- Under the heat-scaled closed pinned bridge law, the phase of a root
test can be rotated to the fixed endpoint with no change in its weight.
The result keeps every torus winding. -/
theorem lintegral_shortProbeDiagonalPinned_weightedPhase_eq_root (L : SideLength)
    {t : ℝ} (ht : 0 < t) (field : ℝ) {D U : Set (Torus L)} (hD : MeasurableSet D) (hU : MeasurableSet U)
    (s : Time) :
    let b : Box := ⟨1, L⟩
    let W (γ : ConfigurationPath 1 L) := ENNReal.ofReal (Real.exp
      (field * shortProbePinnedAction L t (D.indicator 1) γ))
    let H := freeTorusHeatKernel L t 0 0
    (∫⁻ x, H * ∫⁻ γ, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ s 0) * W γ
      ∂freePinnedPathLaw b t (shortProbeDiagonalEndpoints L x)) =
      ∫⁻ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
        (H * ∫⁻ γ, W γ ∂freePinnedPathLaw b t (shortProbeDiagonalEndpoints L x)) := by
  intro b W H
  let g := U.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let μ := (volume : Measure (Torus L)).prod (coordinateBridge 1)
  let d (n : Direction b → ℤ) := displacementPDF b t (fun j ↦ (n j : ℝ) * L.val)
  let F (n : Direction b → ℤ) (p : Torus L × CoordinatePaths 1) :=
    ENNReal.ofReal (Real.exp (field * t * torusWindingBridgeOccupation L t n D p))
  let P (n : Direction b → ℤ) (p : Torus L × CoordinatePaths 1) := torusWindingBridgePosition L t n p s
  have hW : Measurable W := ((measurable_shortProbePinnedAction L t (measurable_const.indicator hD)).const_mul field).exp.ennreal_ofReal
  have hg : Measurable g := measurable_const.indicator hU
  have hF (n : Direction b → ℤ) : Measurable (F n) :=
    ((measurable_torusWindingBridgeOccupation L t n hD).const_mul (field * t)).exp.ennreal_ofReal
  have hP (n : Direction b → ℤ) : Measurable (P n) :=
    (continuous_torusWindingBridgePosition L t n).measurable.comp (measurable_id.prodMk measurable_const)
  have hW' (x : Torus L) (n : Direction b → ℤ) (β : CoordinatePaths 1) :
      W (loopBranchPath b t (shortProbeDiagonalEndpoints L x) (n, β)) = F n (x, β) := by
    have hPos (u : Time) : loopBranchPath b t (shortProbeDiagonalEndpoints L x) (n, β) u 0 =
        torusWindingBridgePosition L t n (x, β) u := by
      unfold loopBranchPath torusWindingBridgePosition
      rw [shortProbeDiagonalEndpoints_winding]
      rfl
    unfold W F shortProbePinnedAction torusWindingBridgeOccupation
    simp_rw [hPos, ← mul_assoc field t]
    rfl
  have hHeat (x : Torus L) {w : ConfigurationPath 1 L → ℝ≥0∞} (hw : Measurable w) :
      H * (∫⁻ γ, w γ ∂freePinnedPathLaw b t (shortProbeDiagonalEndpoints L x)) =
        ∑' n : Direction b → ℤ, d n * ∫⁻ β, w (loopBranchPath b t (shortProbeDiagonalEndpoints L x) (n, β))
          ∂coordinateBridge 1 := by
    have hK := freeEndpointKernel_pos_ne_top b ht (shortProbeDiagonalEndpoints L x)
    rw [endpointKernel_shortProbeDiagonalEndpoints L t x] at hK
    rw [lintegral_freePinnedPathLaw b _ _ hw, endpointKernel_shortProbeDiagonalEndpoints L t x]
    change H * (bridgeEndpointKernel b t w (shortProbeDiagonalEndpoints L x) / H) = _
    rw [mul_comm H, ENNReal.div_mul_cancel hK.1.ne' hK.2]
    unfold bridgeEndpointKernel bridgeWeightAverage
    simp only [d, loopBranchPath]
    apply tsum_congr
    intro n
    rw [shortProbeDiagonalEndpoints_winding]
  have hLeft (x : Torus L) : H * (∫⁻ γ, g (γ s 0) * W γ ∂freePinnedPathLaw b t (shortProbeDiagonalEndpoints L x)) =
      ∑' n : Direction b → ℤ, d n * ∫⁻ β, g (P n (x, β)) * F n (x, β) ∂coordinateBridge 1 := by
    have hEval : Measurable (fun γ : ConfigurationPath 1 L ↦ γ s 0) :=
      (measurable_pi_apply 0).comp (continuous_eval_const s).measurable
    have hw : Measurable (fun γ : ConfigurationPath 1 L ↦ g (γ s 0) * W γ) :=
      (hg.comp hEval).mul hW
    rw [hHeat x hw]
    apply tsum_congr
    intro n
    congr 1
    apply lintegral_congr
    intro β
    rw [hW']
    unfold P torusWindingBridgePosition loopBranchPath
    rw [shortProbeDiagonalEndpoints_winding]
    rfl
  have hRight (x : Torus L) : g x * (H * ∫⁻ γ, W γ ∂freePinnedPathLaw b t (shortProbeDiagonalEndpoints L x)) =
      ∑' n : Direction b → ℤ, d n * ∫⁻ β, g x * F n (x, β) ∂coordinateBridge 1 := by
    rw [hHeat x hW, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    simp_rw [hW']
    have hFn : Measurable (fun β : CoordinatePaths 1 ↦ F n (x, β)) :=
      (hF n).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hFn]
    ac_rfl
  have hIntegrate {G : (Direction b → ℤ) → Torus L × CoordinatePaths 1 → ℝ≥0∞}
      (hG : ∀ n, Measurable (G n)) :
      (∫⁻ x, ∑' n, d n * ∫⁻ β, G n (x, β) ∂coordinateBridge 1) = ∑' n, d n * ∫⁻ p, G n p ∂μ := by
    rw [lintegral_tsum (fun n ↦ ((hG n).lintegral_prod_right'.const_mul (d n)).aemeasurable)]
    apply tsum_congr
    intro n
    rw [lintegral_const_mul _ (hG n).lintegral_prod_right', lintegral_prod _ (hG n).aemeasurable]
  change (∫⁻ x, H * ∫⁻ γ, g (γ s 0) * W γ ∂freePinnedPathLaw b t (shortProbeDiagonalEndpoints L x)) =
    ∫⁻ x, g x * (H * ∫⁻ γ, W γ ∂freePinnedPathLaw b t (shortProbeDiagonalEndpoints L x))
  simp_rw [hLeft, hRight]
  have hGL (n : Direction b → ℤ) : Measurable
      (fun p : Torus L × CoordinatePaths 1 ↦ g (P n p) * F n p) :=
    (hg.comp (hP n)).mul (hF n)
  have hGR (n : Direction b → ℤ) : Measurable
      (fun p : Torus L × CoordinatePaths 1 ↦ g p.1 * F n p) :=
    (hg.comp measurable_fst).mul (hF n)
  rw [hIntegrate hGL, hIntegrate hGR]
  apply tsum_congr
  intro n
  congr 1
  exact lintegral_torusWindingBridgeOccupation_reroot L t field n hD s hg

end
end BoseEinstein
