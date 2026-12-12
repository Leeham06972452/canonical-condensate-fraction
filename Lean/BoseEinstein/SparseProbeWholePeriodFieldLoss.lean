import BoseEinstein.SparseProbeWholePeriodDirect
import BoseEinstein.SparseProbeSurvivingProposals
import BoseEinstein.ShortProbeCycleOccupationPieces

/-! Uniform sparse-field loss for the two actual direct warm bridges. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex sparseRootArmCoordinate from BoseEinstein.SparseProbeWholePeriodDirect
open private ofReal_staticProbeHalfOccupation_eq from BoseEinstein.SparseProbeSurvivingProposals

noncomputable section

private theorem sparseWholePeriodFieldWeight_chain (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (ω : ConfigurationPath b.particles b.side) :
    wholePeriodFieldWeight b (openArmChainDuration last lengths).val w ω =
      ∏ i : Fin (lengths.length + 1), wholePeriodFieldWeight b (openArmPieceDuration last lengths i).val w
        (openArmChainPiece b lengths.length (openArmChainCut b last lengths ω) i) := by
  induction lengths generalizing ω with
  | nil =>
    change wholePeriodFieldWeight b last.val w ω = ∏ _i : Fin 1, wholePeriodFieldWeight b last.val w ω
    rw [Fin.prod_univ_one]
  | cons first tail ih =>
    let r := openArmChainDuration last tail
    let u := subperiodCutTime first.val r.val first.property r.property
    rw [Fin.prod_univ_succ]
    change wholePeriodFieldWeight b (first.val + r.val) w ω =
      wholePeriodFieldWeight b first.val w (ω.comp (prefixTime u)) *
        ∏ i : Fin (tail.length + 1), wholePeriodFieldWeight b (openArmPieceDuration last tail i).val w
          (openArmChainPiece b tail.length (openArmChainCut b last tail (ω.comp (suffixTime u))) i)
    rw [wholePeriodFieldWeight_splitTime b first.property r.property hw hC]
    change wholePeriodFieldWeight b first.val w (ω.comp (prefixTime u)) *
      wholePeriodFieldWeight b r.val w (ω.comp (suffixTime u)) = _
    congr 1
    exact ih (ω.comp (suffixTime u))

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The sum of the two actual arm actions on the synchronized period. -/
def sparseWholePeriodLiveAction (w : Torus b.side → ℝ) (ω : s.ArmArray) : ℝ :=
  ∑ a : s.Arm, s.armDuration.val * staticFieldHalfOccupation ⟨1, b.side⟩ w (ω a)

theorem sparseWholePeriodLiveField_eq_exp_action {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (ω : s.ArmArray) :
    s.sparseWholePeriodLiveField w ω = ENNReal.ofReal (Real.exp (-s.sparseWholePeriodLiveAction w ω)) := by
  have hOne (a : s.Arm) : (∏ i : Fin (s.lengths.length + 1),
      wholePeriodFieldWeight ⟨1, b.side⟩ s.halfTime.val w ((s.cutArm (ω a)).2 i)) =
      wholePeriodFieldWeight ⟨1, b.side⟩ s.armDuration.val w (ω a) := by
    change _ = wholePeriodFieldWeight ⟨1, b.side⟩ (openArmChainDuration s.halfTime s.lengths).val w (ω a)
    rw [sparseWholePeriodFieldWeight_chain ⟨1, b.side⟩ s.halfTime s.lengths hw hC]
    apply Finset.prod_congr rfl
    intro i _
    have hTime : openArmPieceDuration s.halfTime s.lengths i = s.halfTime :=
      openArmPieceDuration_replicate s.halfTime (MarkedSegment.halfPieces k - 1) i
    rw [hTime]
    congr 1
    exact openArmPieceCoordinates_flatten_apply _ _ _ _
  unfold sparseWholePeriodLiveField sparseWholePeriodLiveAction
  simp_rw [hOne]
  simp only [wholePeriodFieldWeight, staticFieldHalfWeight, ← neg_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact (ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)).symm

private theorem sparseWholePeriodHalfOccupation_reverse {w : Torus b.side → ℝ}
    (ω : ConfigurationPath 1 b.side) :
    staticFieldHalfOccupation ⟨1, b.side⟩ w (reverseConfigurationPath 1 b.side ω) =
      staticFieldHalfOccupation ⟨1, b.side⟩ w ω :=
  unitInterval.measurePreserving_symm.integral_comp unitInterval.symmMeasurableEquiv.measurableEmbedding
    (fun u ↦ ∑ i : Fin 1, w (ω u i))

set_option maxHeartbeats 1000000 in
private theorem sparseWholePeriodHalfOccupation_direct_eq [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (d : Fin 2) (y : Point) (β : Bridge.Noise)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    ENNReal.ofReal (s.armDuration.val * staticFieldHalfOccupation ⟨1, b.side⟩ w
      (s.sparseWholePeriodDirectArm root z d y β)) =
      staticProbeDirectBridgeAction b.side s.armDuration.val (ENNReal.ofReal ∘ w)
        (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2)) y β := by
  let j := sparseRootArmIndex s root d
  let x := localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z j.2)
  let ω := openArmPinnedSamplePath b.side s.armDuration.val (x, y, β)
  change ENNReal.ofReal (s.armDuration.val * staticFieldHalfOccupation ⟨1, b.side⟩ w
    (if j.2 then ω else reverseConfigurationPath 1 b.side ω)) = _
  by_cases h : j.2 = true
  · rw [ite_eq_left h]
    exact ofReal_staticProbeHalfOccupation_eq b s.armDuration.property.le hw hw₀ hC x y β
  · rw [ite_eq_right h, sparseWholePeriodHalfOccupation_reverse]
    exact ofReal_staticProbeHalfOccupation_eq b s.armDuration.property.le hw hw₀ hC x y β

private theorem sparseWholePeriodDirectArms_apply [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (y₀ y₁ : Point) (β : Bridge.Noise × Bridge.Noise) (d : Fin 2) :
    s.sparseWholePeriodDirectArms root z y₀ y₁ β (sparseRootArmIndex s root d) =
      if d = 0 then s.sparseWholePeriodDirectArm root z 0 y₀ β.1 else s.sparseWholePeriodDirectArm root z 1 y₁ β.2 := by
  let p := s.sparseWholePeriodDirectArms root z y₀ y₁ β
  let E := sparseRootArmCoordinate s root
  have h : E p = (s.sparseWholePeriodDirectArm root z 0 y₀ β.1, s.sparseWholePeriodDirectArm root z 1 y₁ β.2) :=
    E.apply_symm_apply _
  fin_cases d
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private theorem sparseWholePeriodLiveAction_direct_eq [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (y₀ y₁ : Point) (β : Bridge.Noise × Bridge.Noise)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    ENNReal.ofReal (s.sparseWholePeriodLiveAction w (s.sparseWholePeriodDirectArms root z y₀ y₁ β)) =
      staticProbeDirectBridgeAction b.side s.armDuration.val (ENNReal.ofReal ∘ w)
        (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z true)) y₀ β.1 +
      staticProbeDirectBridgeAction b.side s.armDuration.val (ENNReal.ofReal ∘ w)
        (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z false)) y₁ β.2 := by
  unfold sparseWholePeriodLiveAction
  rw [← (sparseRootArmIndex s root).sum_comp, Fin.sum_univ_two, s.sparseWholePeriodDirectArms_apply,
    s.sparseWholePeriodDirectArms_apply]
  simp only [ite_true, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  have hPos (ω : ConfigurationPath 1 b.side) :
      0 ≤ s.armDuration.val * staticFieldHalfOccupation ⟨1, b.side⟩ w ω :=
    mul_nonneg s.armDuration.property.le (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw₀ _)
  rw [ENNReal.ofReal_add (hPos _) (hPos _), s.sparseWholePeriodHalfOccupation_direct_eq root z 0 y₀ β.1 hw hw₀ hC,
    s.sparseWholePeriodHalfOccupation_direct_eq root z 1 y₁ β.2 hw hw₀ hC]
  rfl

set_option maxHeartbeats 1400000 in
/-- The mean positive source action is uniformly `O(ε)` at every pair
of anchors, with the exact chronological bridge readout. -/
theorem exists_lintegral_sparseWholePeriodLiveAction_direct_sparse_le {C : ℝ≥0∞}
    (hC : C ≠ ∞) {ν : ℝ} (hν : ν < 1) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧
      ∀ {ι : Type*} [Fintype ι] {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
        [Subsingleton s.Active] (root : s.Active) (sites : ι → Torus b.side) {r K : ℝ},
        0 < r → r ≤ K → 4 * K < b.side.val → s.armDuration.val ≤ 4 * K ^ 2 →
        SparseTorusGrowth b.side sites r K C ν →
        ∀ (ε : ℝ) {w : Torus b.side → ℝ}, Measurable w → (∀ x, 0 ≤ w x) →
          ∀ (M : ℝ), (∀ x, |w x| ≤ M) →
          (∀ x, ENNReal.ofReal (w x) ≤ ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope b.side r sites x) →
        ∀ (z : s.RootRemovedExposed root → Torus b.side) (y₀ y₁ : Point),
        (∫⁻ β, ENNReal.ofReal (s.sparseWholePeriodLiveAction w (s.sparseWholePeriodDirectArms root z y₀ y₁ β))
          ∂Bridge.law.prod Bridge.law) ≤ A * ENNReal.ofReal ε := by
  obtain ⟨A, hA, hKato⟩ := exists_lintegral_staticProbeDirectBridgeAction_sparse_le hC hν
  refine ⟨A + A, ENNReal.add_ne_top.mpr ⟨hA, hA⟩, ?_⟩
  intro ι _ b k s _ root sites r K hr hrK hSide hTime hGrowth ε w hw hw₀ M hM hDom z y₀ y₁
  let g (d : Bool) (y : Point) := staticProbeDirectBridgeAction b.side s.armDuration.val (ENNReal.ofReal ∘ w)
    (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z d)) y
  have hMeas (d : Bool) (y : Point) : Measurable (g d y) :=
    (measurable_katoTorusPathAction b.side s.armDuration.val hw.ennreal_ofReal).comp
      ((measurable_openArmPinnedSamplePath b.side s.armDuration.val).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  simp_rw [s.sparseWholePeriodLiveAction_direct_eq root z y₀ y₁ _ hw hw₀ hM]
  let f₀ := g true y₀ ∘ (Prod.fst : Bridge.Noise × Bridge.Noise → Bridge.Noise)
  let f₁ := g false y₁ ∘ (Prod.snd : Bridge.Noise × Bridge.Noise → Bridge.Noise)
  change (∫⁻ β, f₀ β + f₁ β ∂Bridge.law.prod Bridge.law) ≤ _
  have hf₀ : Measurable f₀ := (hMeas true y₀).comp measurable_fst
  rw [lintegral_add_left hf₀]
  have h0 := (lintegral_map (μ := Bridge.law.prod Bridge.law) (hMeas true y₀) (measurable_fst (β := Bridge.Noise))).symm
  have h1 := (lintegral_map (μ := Bridge.law.prod Bridge.law) (hMeas false y₁) (measurable_snd (α := Bridge.Noise))).symm
  change (∫⁻ β, f₀ β ∂Bridge.law.prod Bridge.law) = _ at h0
  change (∫⁻ β, f₁ β ∂Bridge.law.prod Bridge.law) = _ at h1
  rw [h0, h1, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul, add_mul]
  exact add_le_add (hKato b.side sites hr hrK hSide s.armDuration.property hTime hGrowth ε _ hDom _ _)
    (hKato b.side sites hr hrK hSide s.armDuration.property hTime hGrowth ε _ hDom _ _)

end
end BoseEinstein.OpenArmWholePeriodStitch
