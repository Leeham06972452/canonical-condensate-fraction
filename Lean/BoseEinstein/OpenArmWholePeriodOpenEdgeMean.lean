import BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
import BoseEinstein.OpenArmWholePeriodCutoffEdgeMean

/-! The physical two-pin marginals used by the reopened cutoff expansion. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private openRootFreezeArmKernel_anchor_ae from BoseEinstein.OpenArmWholePeriodOpenRootCutoff
open private openRootNormalizedArmKernel_apply from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (x y : Torus b.side) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "R" => RemainingArm F
local notation "Path" => ConfigurationPath 1 b.side
local notation "A" => s.FreezeArm
local notation "tested" => s.openRootTestedArmKernel t.root v x y r reg clearance cap visitors F fill
local notation "normArm" => s.openRootNormalizedArmKernel t.root v x y r reg clearance cap visitors F fill
local notation "norm" => s.openRootNormalizedProductKernel t.root v x y r reg clearance cap visitors F fill
local notation "geom" => s.openRootPhysicalFreezeGeometry t.root x r reg clearance cap visitors fill
local notation "allowed" => OpenArmLocalVertexFreezeGeometry.allowedArms geom Finset.univ F
  (s.openRootPhysicalFreezeEnds t.root x y) fill

private def readPath (p : A) : Path := openArmPinnedSamplePath b.side s.armDuration.val p.2

omit [Fintype s.Exterior] in
private theorem measurable_readPath : Measurable (readPath s) :=
  (measurable_openArmPinnedSamplePath b.side s.armDuration.val).comp measurable_snd

/-- Actual anchor-to-mark pins on the original lifted bridge, using the
appropriate endpoint when the distinguished name is split. -/
def openRootAcceptedPins (z : Z) (j : R) : LabelledEndpoints ⟨1, b.side⟩ :=
  let a := s.freezeArmIndex j.val
  s.freezePins a ((s.splitRootExposed t.root).symm ((if a.2 then y else x), z.1.1))

def openRootNormalizedPath (z : Z) (j : R) : Measure Path := ((normArm j) z).map (readPath s)

local notation "projected" => s.openRootNormalizedPath t v x y r reg clearance cap visitors fill

instance (z : Z) (j : R) : IsProbabilityMeasure (projected z j) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_readPath s).aemeasurable).mpr inferInstance

/-- The physical unary law is dominated by its own original split pinned law. -/
theorem openRootTestedArmKernel_le (z : Z) (j : R) :
    tested j z ≤ s.openRootFreezeArmKernel t.root x y j.val z.1 := by
  rw [s.openRootTestedArmKernel_apply]
  calc
    _ ≤ ((s.openRootFreezeArmKernel t.root x y j.val z.1).restrict (allowed z j)).withDensity 1 :=
      withDensity_mono (Filter.Eventually.of_forall fun a ↦ s.physicalFreezeUnaryDensity_le_one F v j (attachFreezeRecord s t.root x F z, a))
    _ ≤ _ := by rw [withDensity_one]; exact Measure.restrict_le_self

/-- A nonzero physical branch is sampled inside the actual individual
test and at precisely the observed anchor. -/
theorem openRootNormalizedArm_allowed_ae (z : Z) (j : R) (hNZ : tested j z univ ≠ 0) :
    ∀ᵐ a ∂normArm j z, a ∈ allowed z j ∧
      openArmPhysicalAnchor b.side a = s.observedFreezeAnchor F (attachFreezeRecord s t.root x F z).1.1 j := by
  have hT : MeasurableSet (allowed z j) := measurable_prodMk_left (x := z)
    ((geom).measurableSet_recordedSectionArmAllowed Finset.univ F (s.openRootPhysicalFreezeEnds t.root x y)
      (s.measurable_openRootPhysicalFreezeEnds t.root x y) fill j)
  have hDom : tested j z ≪ (s.openRootFreezeArmKernel t.root x y j.val z.1).restrict (allowed z j) := by
    rw [s.openRootTestedArmKernel_apply]
    exact withDensity_absolutelyContinuous _ _
  have hAnchor : ∀ᵐ a ∂tested j z, openArmPhysicalAnchor b.side a =
      s.observedFreezeAnchor F (attachFreezeRecord s t.root x F z).1.1 j :=
    (Measure.absolutelyContinuous_of_le (s.openRootTestedArmKernel_le t v x y r reg clearance cap visitors fill z j)).ae_le
      (openRootFreezeArmKernel_anchor_ae s t.root x y F z j)
  have hAllowed : ∀ᵐ a ∂tested j z, a ∈ allowed z j := hDom.ae_le (ae_restrict_mem hT)
  erw [openRootNormalizedArmKernel_apply s t x y r reg clearance cap visitors fill v z j, ite_eq_right hNZ]
  exact Measure.ae_smul_measure (hAllowed.and hAnchor) _

theorem openRootNormalizedPath_le_two_smul (z : Z) (j : R) (hHalf : (2 : ℝ≥0∞)⁻¹ ≤ tested j z univ) :
    projected z j ≤ (2 : ℝ≥0∞) • freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.openRootAcceptedPins t x y z j) := by
  let ref := s.openRootFreezeArmKernel t.root x y j.val z.1
  have hNZ : tested j z univ ≠ 0 := ((show 0 < (2 : ℝ≥0∞)⁻¹ by norm_num).trans_le hHalf).ne'
  have hM : (tested j z univ)⁻¹ ≤ 2 := by simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hHalf
  have hRef : ref = openArmTaggedLiftedPinnedKernel (s.freezeArmIndex j.val) b.side s.armDuration.property
      (s.openRootAcceptedPins t x y z j) := rfl
  have hm : ref.map (readPath s) = freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.openRootAcceptedPins t x y z j) := by
    have hRead : readPath s = openArmPinnedSamplePath b.side s.armDuration.val ∘ (Prod.snd : A → OpenArmPinnedSample) := rfl
    rw [hRef, ← Kernel.map_apply _ (measurable_readPath s), hRead, openArmTaggedLiftedPinnedKernel_map_path]
    rfl
  unfold openRootNormalizedPath
  erw [openRootNormalizedArmKernel_apply s t x y r reg clearance cap visitors fill v z j, ite_eq_right hNZ,
    Measure.map_smul _ (measurable_readPath s).aemeasurable, ← hm]
  intro E
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' hM (Measure.map_mono (s.openRootTestedArmKernel_le t v x y r reg clearance cap visitors fill z j)
    (measurable_readPath s) E)

theorem openRootNormalizedPath_confined_ae (z : Z) (j : R) (hNZ : tested j z univ ≠ 0) :
    ∀ᵐ γ ∂projected z j, γ ∈ deletionArmConfined b.side
      (s.observedFreezeAnchor F (attachFreezeRecord s t.root x F z).1.1 j) (10 * r) := by
  apply (ae_map_iff (measurable_readPath s).aemeasurable (measurableSet_deletionArmConfined ..)).mpr
  filter_upwards [s.openRootNormalizedArm_allowed_ae t v x y r reg clearance cap visitors fill z j hNZ] with a ha
  have hConf := (s.confinement_and_cap_of_openRootAllowed t.root x y r reg clearance cap visitors F fill z j a ha.2 ha.1).1
  intro q
  change torusDistance b.side (s.observedFreezeAnchor F (attachFreezeRecord s t.root x F z).1.1 j)
    (openArmPinnedSamplePath b.side s.armDuration.val a.2 q 0) ≤ 10 * r
  rw [openArmPinnedSamplePath_apply, ← ha.2]
  exact torusDistance_projected_leg_le_of_confined b.side hConf q

set_option maxHeartbeats 900000 in
/-- The actual reopened edge mean reads the two independent, re-pinned
accepted trajectories on the same chronological interaction clock. -/
theorem integral_openRootFreezeMutualDeficit_eq_projected_pair (z : Z) (e : s.MutualEdge F) (he : ¬ e.IsDiag) :
    let T := s.freezeMutualTimes F e
    (∫ a, s.freezeMutualDeficit F v e (fun j ↦ a j.val) ∂norm z) =
      ∫ p, openArmCanonicalPairDeficit b.side v T.overlap T.phase p ∂(projected z e.out.1).prod (projected z e.out.2) := by
  intro T
  let Q (u : R → A) := (readPath s (u e.out.1), readPath s (u e.out.2))
  let d := openArmCanonicalPairDeficit b.side v T.overlap T.phase
  have hNe : e.out.1 ≠ e.out.2 := by
    intro h
    have hD := Sym2.mk_isDiag_iff.mpr h
    rw [show s(e.out.1, e.out.2) = e from Quot.out_eq e] at hD
    exact he hD
  have hEval (j : R) : Measurable (fun u : R → A ↦ readPath s (u j)) :=
    (measurable_readPath s).comp (measurable_pi_apply j)
  have hQ : Measurable Q := (hEval _).prodMk (hEval _)
  have hInd : iIndepFun (fun (j : R) (u : R → A) ↦ readPath s (u j)) (norm z) :=
    iIndepFun_pi (fun _ ↦ (measurable_readPath s).aemeasurable)
  have hMap (j : R) : (norm z).map (fun u ↦ readPath s (u j)) = projected z j := by
    rw [show (fun u : R → A ↦ readPath s (u j)) = readPath s ∘ Function.eval j from rfl,
      ← Measure.map_map (measurable_readPath s) (measurable_pi_apply j)]
    exact congrArg (fun m : Measure A ↦ m.map (readPath s))
      (s.map_eval_openRootNormalizedProductKernel t x y r reg clearance cap visitors fill v z j)
  have hPair : (norm z).map Q = (projected z e.out.1).prod (projected z e.out.2) := by
    change (norm z).map (fun u ↦ (readPath s (u e.out.1), readPath s (u e.out.2))) = _
    rw [(hInd.indepFun hNe).map_prod_eq_prod_map_map (hEval _).aemeasurable (hEval _).aemeasurable, hMap, hMap]
  have := T.sfinite_phase
  have hd : Measurable d := measurable_openArmCanonicalPairDeficit b.side v T.closed_overlap T.phase
  rw [← hPair, integral_map hQ.aemeasurable hd.aestronglyMeasurable]
  rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
