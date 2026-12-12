import BoseEinstein.SparseProbeWholePeriodHardSphere
import BoseEinstein.DeletionTransportLiftedDirectContribution

/-! Direct Euclidean windings in the exact two warm replacement arms. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseWholePeriodTwoArms from BoseEinstein.SparseProbeWholePeriodHardSphere

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

private def sparseRootArmIndex [Subsingleton s.Active] (root : s.Active) : Fin 2 ≃ s.Arm :=
  (finTwoEquiv.trans Equiv.boolNot).trans (sparseWholePeriodTwoArms s root)

private def sparseRootArmCoordinate [Subsingleton s.Active] (root : s.Active) :
    s.ArmArray ≃ᵐ ConfigurationPath 1 b.side × ConfigurationPath 1 b.side :=
  ((MeasurableEquiv.piCongrLeft (fun _ : s.Arm ↦ ConfigurationPath 1 b.side) (s.sparseRootArmIndex root)).symm).trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ConfigurationPath 1 b.side))

private def sparseRootArmLaw [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (x : Torus b.side) (d : Fin 2) :
    Measure (ConfigurationPath 1 b.side) :=
  freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val
    (s.armEndpoints (s.sparseRootInsert root z x) (s.sparseRootArmIndex root d))

private instance [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (x : Torus b.side) (d : Fin 2) :
    IsProbabilityMeasure (s.sparseRootArmLaw root z x d) :=
  isProbabilityMeasure_freePinnedPathLaw _ s.armDuration.property _

private theorem measurePreserving_sparseRootArmCoordinate [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (x : Torus b.side) :
    MeasurePreserving (s.sparseRootArmCoordinate root) (s.armPrior (s.sparseRootInsert root z x))
      ((s.sparseRootArmLaw root z x 0).prod (s.sparseRootArmLaw root z x 1)) := by
  let g (a : s.Arm) := freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val
    (s.armEndpoints (s.sparseRootInsert root z x) a)
  have (a : s.Arm) : IsProbabilityMeasure (g a) :=
    isProbabilityMeasure_freePinnedPathLaw _ s.armDuration.property _
  let e := s.sparseRootArmIndex root
  have hE := (measurePreserving_piCongrLeft g e).symm
    (MeasurableEquiv.piCongrLeft (fun _ : s.Arm ↦ ConfigurationPath 1 b.side) e)
  exact (measurePreserving_piFinTwo (s.sparseRootArmLaw root z x)).comp hE

/-- The two proposed physical paths use the actual outer pins and the
specified Euclidean lifts of their new common root. -/
def sparseWholePeriodDirectArm [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (d : Fin 2) (y : Point) (β : Bridge.Noise) :
    ConfigurationPath 1 b.side :=
  let a := s.sparseRootArmIndex root d
  s.chronologicalFreezeArm a (a, localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z a.2), y, β)

theorem measurable_sparseWholePeriodDirectArm [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (d : Fin 2) (y : Point) :
    Measurable (s.sparseWholePeriodDirectArm root z d y) :=
  (s.measurable_chronologicalFreezeArm _).comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

/-- Gaussian factor attached to the direct winding in the selected arm. -/
def sparseWholePeriodDirectGaussian [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (d : Fin 2) (y : Point) : ℝ≥0∞ :=
  deletionArmDirectGaussian s.armDuration.val (fun j ↦ y j -
    localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z (s.sparseRootArmIndex root d).2) j)

private theorem sparseRootArmDirectMeasure_le [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (d : Fin 2)
    (x : Torus b.side) (y : Point) (hy : localTorusPositionProject b.side y = x) :
    s.sparseWholePeriodDirectGaussian root z d y • (Bridge.law.map (s.sparseWholePeriodDirectArm root z d y)) ≤
      freeTorusHeatKernel b.side s.armDuration.val (s.sparseWholePeriodAnchor root z (s.sparseRootArmIndex root d).2) x •
        s.sparseRootArmLaw root z x d := by
  let a := s.sparseRootArmIndex root d
  let e := (fun _ : Fin 1 ↦ s.sparseWholePeriodAnchor root z a.2, fun _ : Fin 1 ↦ x)
  let A := s.chronologicalFreezeArm a
  let g (β : Bridge.Noise) := (a, localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z a.2), y, β)
  have hA : Measurable A := s.measurable_chronologicalFreezeArm a
  have hG : Measurable g := measurable_const.prodMk
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let E := s.sparseRootInsert root z x
  have hPin : s.freezePins a E = e := s.freezePins_sparseRootInsert_eq root z a.2 x
  let F : s.FreezeExterior := (E, fun _ ↦ ContinuousMap.const Time (fun _ : Fin 1 ↦ 0))
  have hArm : s.freezeArmKernel (root, d) F = openArmTaggedLiftedPinnedKernel a b.side s.armDuration.property e := by
    rw [freezeArmKernel, Kernel.comap_apply]
    change openArmTaggedLiftedPinnedKernel a b.side s.armDuration.property (s.freezePins a E) = _
    rw [hPin]
  have hLaw : (openArmTaggedLiftedPinnedKernel a b.side s.armDuration.property e).map A =
      s.sparseRootArmLaw root z x d := by
    rw [← hArm]
    exact s.map_freezeArmKernel_chronological (root, d) F
  apply Measure.le_iff.mpr
  intro U hU
  let f := U.indicator (fun _ : ConfigurationPath 1 b.side ↦ (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hU
  have h := openArmTaggedLiftedPinnedKernel_directContribution_le a b.side s.armDuration.property e y hy (hf.comp hA)
  change s.sparseWholePeriodDirectGaussian root z d y * (∫⁻ β, f ((A ∘ g) β) ∂Bridge.law) ≤
    freeTorusHeatKernel b.side s.armDuration.val (s.sparseWholePeriodAnchor root z a.2) x *
      ∫⁻ p, f (A p) ∂openArmTaggedLiftedPinnedKernel a b.side s.armDuration.property e at h
  rw [← lintegral_map hf (hA.comp hG), ← lintegral_map hf hA, hLaw,
    lintegral_indicator_const hU, lintegral_indicator_const hU, one_mul, one_mul] at h
  exact h

/-- Rebuild the two replacements in their actual arm-array coordinates. -/
def sparseWholePeriodDirectArms [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (y₀ y₁ : Point) (β : Bridge.Noise × Bridge.Noise) :
    s.ArmArray :=
  (s.sparseRootArmCoordinate root).symm
    (s.sparseWholePeriodDirectArm root z 0 y₀ β.1, s.sparseWholePeriodDirectArm root z 1 y₁ β.2)

set_option maxHeartbeats 1500000 in
/-- Keeping one winding in each bridge gives a lower bound under the exact
warm replant law, with the two Euclidean bridge noises independent. -/
theorem sparseWholePeriodDirectContribution_le [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (x : Torus b.side)
    (y₀ y₁ : Point) (hy₀ : localTorusPositionProject b.side y₀ = x)
    (hy₁ : localTorusPositionProject b.side y₁ = x) {f : s.ArmArray → ℝ≥0∞} (hf : Measurable f) :
    (s.sparseWholePeriodDirectGaussian root z 0 y₀ * s.sparseWholePeriodDirectGaussian root z 1 y₁) *
      (∫⁻ β, f (s.sparseWholePeriodDirectArms root z y₀ y₁ β) ∂Bridge.law.prod Bridge.law) ≤
      s.armHeat (s.sparseRootInsert root z x) * ∫⁻ ω, f ω ∂s.armPrior (s.sparseRootInsert root z x) := by
  let E := s.sparseRootArmCoordinate root
  let g₀ := s.sparseWholePeriodDirectArm root z 0 y₀
  let g₁ := s.sparseWholePeriodDirectArm root z 1 y₁
  let K (d : Fin 2) := freeTorusHeatKernel b.side s.armDuration.val
    (s.sparseWholePeriodAnchor root z (s.sparseRootArmIndex root d).2) x
  let ν (d : Fin 2) := s.sparseRootArmLaw root z x d
  let D := s.sparseWholePeriodDirectGaussian root z 0 y₀ * s.sparseWholePeriodDirectGaussian root z 1 y₁
  let f' := f ∘ E.symm
  have hf' : Measurable f' := hf.comp E.symm.measurable
  have h₀ : Measurable g₀ := s.measurable_sparseWholePeriodDirectArm root z 0 y₀
  have h₁ : Measurable g₁ := s.measurable_sparseWholePeriodDirectArm root z 1 y₁
  have hFin : IsFiniteMeasure (K 1 • ν 1) := (ν 1).smul_finite (freeTorusHeatKernel_ne_top b.side s.armDuration.property _ _)
  have hDom := Measure.prod_mono (s.sparseRootArmDirectMeasure_le root z 0 x y₀ hy₀)
    (s.sparseRootArmDirectMeasure_le root z 1 x y₁ hy₁)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul] at hDom
  change D • (Bridge.law.map g₀).prod (Bridge.law.map g₁) ≤ (K 0 * K 1) • (ν 0).prod (ν 1) at hDom
  rw [Measure.map_prod_map Bridge.law Bridge.law h₀ h₁] at hDom
  have h := lintegral_mono' (f := f') (g := f') hDom (fun _ ↦ le_rfl)
  rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
    lintegral_map hf' (h₀.prodMap h₁)] at h
  have hE : MeasurePreserving E (s.armPrior (s.sparseRootInsert root z x)) ((ν 0).prod (ν 1)) :=
    s.measurePreserving_sparseRootArmCoordinate root z x
  rw [← hE.map_eq, lintegral_map hf' E.measurable] at h
  have hHeat : K 0 * K 1 = s.armHeat (s.sparseRootInsert root z x) := by
    rw [s.sparseWholePeriod_armHeat_eq root z x]
    change freeTorusHeatKernel b.side s.armDuration.val (s.sparseWholePeriodAnchor root z true) x *
      freeTorusHeatKernel b.side s.armDuration.val (s.sparseWholePeriodAnchor root z false) x = _
    rw [freeTorusHeatKernel_symm b.side s.armDuration.val (s.sparseWholePeriodAnchor root z false) x]
  change D * (∫⁻ β, f (E.symm (Prod.map g₀ g₁ β)) ∂Bridge.law.prod Bridge.law) ≤ _
  simpa only [f', Function.comp_apply, MeasurableEquiv.symm_apply_apply, hHeat] using h

/-- The root paired with its original phase-zero label lies in the target probe. -/
def sparseWholePeriodRootIn (root : s.Active) (D : Set (Torus b.side))
    (p : LabelledEndpoints b × WholePeriodPathArray b) : ℝ≥0∞ :=
  D.indicator (fun _ ↦ 1) (p.1.2 (s.first root.val))

theorem measurable_sparseWholePeriodRootIn (root : s.Active) {D : Set (Torus b.side)} (hD : MeasurableSet D) :
    Measurable (s.sparseWholePeriodRootIn root D) :=
  (measurable_const.indicator hD).comp ((measurable_pi_apply _).comp measurable_fst.snd)

private theorem measurable_sparseWholePeriodLiveWeight_in_arms [Fintype s.Exterior]
    (root : s.Active) (a : {r : ℝ // 0 < r}) {w : Torus b.side → ℝ} (hw : Measurable w)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) (x : Torus b.side)
    (hE : s.sparseWholePeriodExteriorWeight a.val w ξ ≠ 0) :
    Measurable (fun ω : s.ArmArray ↦ s.sparseWholePeriodLiveWeight a.val w (s.sparseRootInsert root z x, (ξ, ω))) := by
  let E := s.sparseWholePeriodExteriorWeight a.val w ξ
  let p (ω : s.ArmArray) : s.PriorSample := (s.sparseRootInsert root z x, (ξ, ω))
  let W (ω : s.ArmArray) :=
    wholePeriodChronologicalInteraction b (.hardSphere a) s.halfTime.val (s.reconstruct (p ω)).2 *
      sparseWholePeriodFieldWeight b s.halfTime.val w (s.reconstruct (p ω)).2
  have hP : Measurable p := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hR := s.measurable_reconstruct.snd.comp hP
  have hW : Measurable W := ((measurable_wholePeriodChronologicalInteraction b _ _).comp hR).mul
    ((measurable_sparseWholePeriodFieldWeight b _ hw).comp hR)
  have hEq (ω : s.ArmArray) : W ω = E * s.sparseWholePeriodLiveWeight a.val w (p ω) := by
    unfold W
    rw [s.sparseWholePeriod_hardSphere_eq_exterior_mul_live, s.sparseWholePeriodFieldWeight_reconstruct_eq]
    change _ = s.sparseWholePeriodExteriorWeight a.val w (p ω).2.1 * _
    unfold sparseWholePeriodExteriorWeight sparseWholePeriodLiveWeight
    ac_rfl
  have hInv : E⁻¹ * E = 1 := ENNReal.inv_mul_cancel hE (s.sparseWholePeriodExteriorWeight_ne_top a.val w ξ)
  have hFun : (fun ω ↦ E⁻¹ * W ω) = fun ω ↦ s.sparseWholePeriodLiveWeight a.val w (p ω) := by
    funext ω
    rw [hEq, ← mul_assoc, hInv, one_mul]
  exact hFun ▸ measurable_const.mul hW

set_option maxHeartbeats 1400000 in
/-- The exact local warm comparison. The target mass retains the two direct
windings on the probe, and the old weight is controlled by the heat between
the original anchors. `hSurvive` is the direct proposal's surviving mass. -/
theorem sparseWholePeriodRootMass_tilted_compare_of_direct [Subsingleton s.Active] [Fintype s.Exterior]
    (root : s.Active) (a : {r : ℝ // 0 < r}) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hw₀ : ∀ x, 0 ≤ w x) (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (y₀ y₁ : Torus b.side → Point)
    (hy₀ : ∀ x ∈ D, localTorusPositionProject b.side (y₀ x) = x)
    (hy₁ : ∀ x ∈ D, localTorusPositionProject b.side (y₁ x) = x)
    {density heat survival : ℝ≥0∞} (hDensity : density ≠ ∞) (hHeat₀ : heat ≠ 0) (hHeatTop : heat ≠ ∞)
    (hHeat : freeTorusHeatKernel b.side (s.armDuration.val + s.armDuration.val)
      (s.sparseWholePeriodAnchor root z true) (s.sparseWholePeriodAnchor root z false) ≤ heat)
    (hGaussian : ∀ x ∈ D, density ≤ s.sparseWholePeriodDirectGaussian root z 0 (y₀ x) *
      s.sparseWholePeriodDirectGaussian root z 1 (y₁ x))
    (old : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞) (hOld : ∀ p, old p ≤ 1)
    (hSurvive : survival ≤ ∫⁻ x in D, ∫⁻ β, s.sparseWholePeriodLiveWeight a.val w
      (s.sparseRootInsert root z x, (ξ, s.sparseWholePeriodDirectArms root z (y₀ x) (y₁ x) β))
        ∂Bridge.law.prod Bridge.law) :
    let W (F : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
        (q : LabelledEndpoints b × WholePeriodPathArray b) :=
      sparseWholePeriodFieldWeight b s.halfTime.val w q.2 * F q
    (density * survival / heat) * s.sparseWholePeriodRootMass root (.hardSphere a) (W old) z ξ ≤
      s.sparseWholePeriodRootMass root (.hardSphere a) (W (s.sparseWholePeriodRootIn root D)) z ξ := by
  intro W
  change (density * survival / heat) * s.sparseWholePeriodRootMass root (.hardSphere a)
      (fun p ↦ sparseWholePeriodFieldWeight b s.halfTime.val w p.2 * old p) z ξ ≤
    s.sparseWholePeriodRootMass root (.hardSphere a)
      (fun p ↦ sparseWholePeriodFieldWeight b s.halfTime.val w p.2 * s.sparseWholePeriodRootIn root D p) z ξ
  rw [s.sparseWholePeriodRootMass_tilted_eq_exterior_mul, s.sparseWholePeriodRootMass_tilted_eq_exterior_mul]
  by_cases hE : s.sparseWholePeriodExteriorWeight a.val w ξ = 0
  · simp only [hE, zero_mul, mul_zero, le_rfl]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ zero_le
  calc
    _ ≤ (density * survival / heat) * heat := mul_le_mul_of_nonneg_left
      ((s.sparseWholePeriodLiveRootMass_le_anchorHeat root a.val hw₀ old hOld z ξ).trans hHeat) zero_le
    _ = density * survival := by
      rw [ENNReal.div_eq_inv_mul, mul_right_comm, ENNReal.inv_mul_cancel hHeat₀ hHeatTop, one_mul]
    _ ≤ density * (∫⁻ x in D, ∫⁻ β, s.sparseWholePeriodLiveWeight a.val w
          (s.sparseRootInsert root z x, (ξ, s.sparseWholePeriodDirectArms root z (y₀ x) (y₁ x) β))
          ∂Bridge.law.prod Bridge.law) := mul_le_mul_of_nonneg_left hSurvive zero_le
    _ ≤ _ := by
      rw [← lintegral_const_mul' _ _ hDensity, ← lintegral_indicator hD, sparseWholePeriodLiveRootMass]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ D
      · rw [Set.indicator_of_mem hx]
        have hRead (ω : s.ArmArray) : s.sparseWholePeriodRootIn root D
            (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))) = 1 := by
          rw [sparseWholePeriodRootIn, s.sparseRootPosition_reconstruct, indicator_of_mem hx]
        simp only [hRead, mul_one]
        exact (mul_le_mul_of_nonneg_right (hGaussian x hx) zero_le).trans
          (s.sparseWholePeriodDirectContribution_le root z x (y₀ x) (y₁ x) (hy₀ x hx) (hy₁ x hx)
            (s.measurable_sparseWholePeriodLiveWeight_in_arms root a hw z ξ x hE))
      · rw [Set.indicator_of_notMem hx]
        exact zero_le

end
end BoseEinstein.OpenArmWholePeriodStitch
