import BoseEinstein.FreePinnedPathLaw
import BoseEinstein.OpenArmBridgeContact
import BoseEinstein.TorusLocalPosition
import BoseEinstein.ConfinementGeometry

/-! # A one-time ball bound for a confined canonical arm -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

/-- The torus path remains in a common chart about `z`. -/
def deletionArmConfined (L : SideLength) (z : Torus L) (R : ℝ) : Set (ConfigurationPath 1 L) :=
  {γ | ∀ s : Time, torusDistance L z (γ s 0) ≤ R}

set_option maxHeartbeats 600000 in
/-- Evaluation of a canonical singleton path followed by its physical distance to a fixed point. -/
theorem continuous_deletionArmDistance (L : SideLength) (z : Torus L) (s : Time) :
    Continuous (fun γ : ConfigurationPath 1 L ↦ torusDistance L z (γ s 0)) := by
  have hEval : Continuous (fun γ : ConfigurationPath 1 L ↦ γ s 0) :=
    (continuous_apply (0 : Fin 1) : Continuous (fun X : Fin 1 → Torus L ↦ X 0)).comp
      (continuous_eval_const s)
  have hCoord (j : Fin 3) : Continuous (fun γ : ConfigurationPath 1 L ↦ γ s 0 j) :=
    (continuous_apply j : Continuous (fun X : Torus L ↦ X j)).comp hEval
  unfold torusDistance
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ ↦
    (continuous_const.dist (hCoord j)).pow 2)

set_option maxHeartbeats 1000000 in
theorem measurableSet_deletionArmConfined (L : SideLength) (z : Torus L) (R : ℝ) :
    MeasurableSet (deletionArmConfined L z R) := by
  have hClosed (s : Time) : IsClosed {γ : ConfigurationPath 1 L | torusDistance L z (γ s 0) ≤ R} :=
    isClosed_le (continuous_deletionArmDistance L z s) continuous_const
  simp only [deletionArmConfined, Set.ofPred_forall]
  exact (isClosed_iInter hClosed).measurableSet

/-- A lift starting in a local circle interval cannot leave it as long
as its projection remains inside it. -/
private theorem confinedLift_abs_le (L : SideLength) {R : ℝ} (hR : R < L.val / 2)
    {f : Time → ℝ} (hf : Continuous f) (h₀ : |f 0| ≤ R)
    (hProj : ∀ s, ‖(f s : AddCircle L.val)‖ ≤ R) (s : Time) : |f s| ≤ R := by
  by_contra! hs
  let q := min (|f s|) ((R + L.val / 2) / 2)
  have hq : R < q := lt_min hs (by linarith)
  have hqL : q ≤ L.val / 2 := (min_le_right _ _).trans (by linarith)
  have hRange : OrdConnected (range fun v ↦ |f v|) := (isPreconnected_range hf.abs).ordConnected
  obtain ⟨v, hv⟩ := hRange.out (mem_range_self (0 : Time)) (mem_range_self s)
    ⟨h₀.trans hq.le, min_le_left _ _⟩
  change |f v| = q at hv
  have hEq : ‖(f v : AddCircle L.val)‖ = |f v| :=
    (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr (by rw [abs_of_pos L.property, hv]; exact hqL)
  exact (not_lt_of_ge (hProj v)) (by rwa [hEq, hv])

private def deletionSingletonNoiseIndex : Fin 3 ≃ Fin 1 × Fin 3 where
  toFun j := (0, j)
  invFun j := j.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

private def deletionSingletonNoise (β : CoordinatePaths 1) : Bridge.Noise := fun j ↦ β (0, j)

private theorem measurePreserving_deletionSingletonNoise :
    MeasurePreserving deletionSingletonNoise (coordinateBridge 1) law :=
  measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ bridgeLaw)
    deletionSingletonNoiseIndex.symm

private theorem bridge_start_zero : ∀ᵐ β ∂coordinateBridge 1, ∀ j : Fin 3, β (0, j) 0 = 0 :=
  ae_all_iff.mpr fun j ↦ (measurePreserving_eval
    (fun _ : Fin 1 × Fin 3 ↦ bridgeLaw) (0, j)).quasiMeasurePreserving.ae
    (bridge_endpoints.mono fun _ h ↦ h.1)

set_option maxHeartbeats 1000000 in
private theorem measurableSet_deletionArmBallEval (L : SideLength) (c : Torus L) (s : Time) (δ : ℝ) :
    MeasurableSet {γ : ConfigurationPath 1 L | torusDistance L (γ s 0) c ≤ δ} := by
  simp only [torusDistance_comm L _ c]
  exact measurableSet_le (continuous_deletionArmDistance L c s).measurable measurable_const

set_option maxHeartbeats 1000000 in
private theorem bridgeWeightAverage_confinedBall_le (L : SideLength) (t : ℝ)
    (z c : Torus L) {R δ w : ℝ} (hSide : 2 * R ≤ L.val / 2)
    (hc : torusDistance L z c ≤ R) (s : Time) (hδ : 0 ≤ δ) (hw : 0 < w)
    (hVar : w ≤ (legVariance t s : ℝ)) (X : Configuration ⟨1, L⟩)
    (d : ConfigurationDisplacement ⟨1, L⟩) :
    bridgeWeightAverage ⟨1, L⟩ t
      ((deletionArmConfined L z R ∩ {γ | torusDistance L (γ s 0) c ≤ δ}).indicator fun _ ↦ 1)
      X d ≤ ENNReal.ofReal ((2 * δ * (Real.sqrt (2 * Real.pi * w))⁻¹) ^ 3) := by
  let x : Point := fun j ↦ torusLocalPosition L z (X 0) j
  let y : Point := fun j ↦ x j + d (0, j)
  let c' : Point := fun j ↦ torusLocalPosition L z c j
  let γ (β : CoordinatePaths 1) := bridgeTrajectory ⟨1, L⟩ t ((d, β), X)
  let S := deletionArmConfined L z R ∩ {γ : ConfigurationPath 1 L | torusDistance L (γ s 0) c ≤ δ}
  let B := {β : Bridge.Noise | dist (leg t x y β s) c' ≤ δ}
  have hB : MeasurableSet B := measurableSet_le ((leg_eval_measurable t x y s).dist measurable_const)
    measurable_const
  have hProj (β : CoordinatePaths 1) (v : Time) (j : Fin 3) :
      (↑(leg t x y (deletionSingletonNoise β) v j) : AddCircle L.val) + z j = γ β v 0 j := by
    have hx : (x j : AddCircle L.val) + z j = X 0 j :=
      congrFun (torusProjectLocalPosition_torusLocalPosition L z (X 0)) j
    have hLeg : leg t x y (deletionSingletonNoise β) v j =
        x j + ((v : ℝ) * d (0, j) + Real.sqrt (2 * t) * β (0, j) v) := by
      change mean x y v j + Real.sqrt (2 * t) * β (0, j) v = _
      dsimp only [mean, y]
      ring
    rw [hLeg, AddCircle.coe_add, add_right_comm, hx]
    rfl
  have hCLift (j : Fin 3) : (c' j : AddCircle L.val) + z j = c j :=
    congrFun (torusProjectLocalPosition_torusLocalPosition L z c) j
  have hCAbs (j : Fin 3) : |c' j| ≤ R :=
    (abs_position_apply_le_norm (torusLocalPosition L z c) j).trans
      (by rwa [norm_torusLocalPosition])
  have hAE : ∀ᵐ β ∂coordinateBridge 1, γ β ∈ S → deletionSingletonNoise β ∈ B := by
    filter_upwards [bridge_start_zero] with β hZero hγ
    have hStart : γ β 0 0 = X 0 := by
      ext j
      change X 0 j + (((0 : ℝ) * d (0, j) + Real.sqrt (2 * t) * β (0, j) 0 : ℝ) :
        AddCircle L.val) = X 0 j
      rw [hZero, mul_zero, zero_mul, add_zero, AddCircle.coe_zero, add_zero]
    have hInit : ‖torusLocalPosition L z (X 0)‖ ≤ R := by
      rw [norm_torusLocalPosition, ← hStart]
      exact hγ.1 0
    change dist (leg t x y (deletionSingletonNoise β) s) c' ≤ δ
    apply (dist_pi_le_iff hδ).mpr
    intro j
    let f (v : Time) := leg t x y (deletionSingletonNoise β) v j
    have hf : Continuous f := (continuous_apply j).comp (leg t x y (deletionSingletonNoise β)).continuous
    have hf₀ : |f 0| ≤ R := by
      have h₀ : f 0 = x j := by
        change mean x y (0 : Time) j + Real.sqrt (2 * t) * β (0, j) 0 = x j
        simp [mean, hZero]
      rw [h₀]
      exact (abs_position_apply_le_norm (torusLocalPosition L z (X 0)) j).trans hInit
    have hfProj (v : Time) : ‖(f v : AddCircle L.val)‖ ≤ R := by
      have h := (coordinateDist_le_torusDistance L z (γ β v 0) j).trans (hγ.1 v)
      rw [dist_comm, ← hProj β v j, dist_eq_norm, add_sub_cancel_right] at h
      exact h
    have hFAbs : |f s| ≤ R := confinedLift_abs_le L (by linarith [L.property]) hf hf₀ hfProj s
    have hHalf : |f s - c' j| ≤ L.val / 2 := by
      rw [sub_eq_add_neg]
      have hSum := (add_le_add hFAbs (hCAbs j)).trans (show R + R ≤ L.val / 2 by linarith)
      exact (abs_add_le _ _).trans (by simpa only [abs_neg] using hSum)
    have hDist := (coordinateDist_le_torusDistance L (γ β s 0) c j).trans hγ.2
    rw [← hProj β s j, ← hCLift j, dist_add_right, dist_eq_norm, ← AddCircle.coe_sub,
      (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
        (by simpa only [abs_of_pos L.property] using hHalf)] at hDist
    rwa [Real.dist_eq]
  calc
    _ = ∫⁻ β, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ β) ∂coordinateBridge 1 := rfl
    _ ≤ ∫⁻ β, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (deletionSingletonNoise β) ∂coordinateBridge 1 := by
      apply lintegral_mono_ae
      filter_upwards [hAE] with β hβ
      by_cases hh : γ β ∈ S
      · rw [indicator_of_mem hh, indicator_of_mem (hβ hh)]
      · rw [indicator_of_notMem hh]
        exact bot_le
    _ = law B := by
      rw [← lintegral_map (measurable_const.indicator hB) measurePreserving_deletionSingletonNoise.measurable,
        measurePreserving_deletionSingletonNoise.map_eq]
      exact lintegral_indicator_one hB
    _ ≤ _ := openArm_bridge_eval_ball_le t x y c' s hw hVar hδ

/-- The one-time Gaussian bound is uniform in the winding, so it also
holds for the free pinned torus law. Confinement selects the local chart,
and the center of the ball can be any point in that chart. -/
theorem freePinnedPathLaw_deletionArmConfinedBall_le (L : SideLength) {t : ℝ} (ht : 0 < t)
    (p : LabelledEndpoints ⟨1, L⟩) (z c : Torus L) {R δ w : ℝ}
    (hSide : 2 * R ≤ L.val / 2) (hc : torusDistance L z c ≤ R)
    (s : Time) (hδ : 0 ≤ δ) (hw : 0 < w) (hVar : w ≤ (legVariance t s : ℝ)) :
    (freePinnedPathLaw ⟨1, L⟩ t p)
      (deletionArmConfined L z R ∩ {γ | torusDistance L (γ s 0) c ≤ δ}) ≤
      ENNReal.ofReal ((2 * δ * (Real.sqrt (2 * Real.pi * w))⁻¹) ^ 3) := by
  let b : Box := ⟨1, L⟩
  let C := ENNReal.ofReal ((2 * δ * (Real.sqrt (2 * Real.pi * w))⁻¹) ^ 3)
  let E := deletionArmConfined L z R ∩ {γ : ConfigurationPath 1 L | torusDistance L (γ s 0) c ≤ δ}
  let Z := bridgeEndpointKernel b t (fun _ ↦ 1) p
  have hE : MeasurableSet E := (measurableSet_deletionArmConfined L z R).inter
    (measurableSet_deletionArmBallEval L c s δ)
  have hZ := freeEndpointKernel_pos_ne_top b ht p
  have hK : bridgeEndpointKernel b t (E.indicator fun _ ↦ 1) p ≤ Z * C := by
    have hZ' : Z = ∑' n : Direction b → ℤ, displacementPDF b t (windingDisplacement b p n) := by
      simp only [Z, bridgeEndpointKernel, bridgeWeightAverage, lintegral_const, measure_univ, mul_one]
    rw [hZ', ← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro n
    exact mul_le_mul_of_nonneg_left
      (bridgeWeightAverage_confinedBall_le L t z c hSide hc s hδ hw hVar p.1 _) bot_le
  rw [freePinnedPathLaw_apply b t p hE, ENNReal.div_eq_inv_mul]
  change Z⁻¹ * _ ≤ C
  exact (mul_le_mul_of_nonneg_left hK bot_le).trans_eq
    (by rw [← mul_assoc, ENNReal.inv_mul_cancel hZ.1.ne' hZ.2, one_mul])

end
end BoseEinstein
