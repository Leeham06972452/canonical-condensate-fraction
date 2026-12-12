import BoseEinstein.DeletionTransportArmGaussian
import BoseEinstein.OpenArmCanonicalPinnedKernel
import BoseEinstein.WindingFibre
import BoseEinstein.OpenArmBridgeContact
import OAI.Analysis.HardSphere.Bridges.ReverseTime

/-! # A retained lift is one winding of the canonical arm -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped ENNReal Topology

noncomputable section

/-- Turn a canonical clock into the clock read from the anchor to the mark. -/
def deletionArmAnchorTime (incoming : Bool) (s : Time) : Time :=
  if incoming then s else reverseTime s

@[simp] theorem deletionArmAnchorTime_apply_apply (incoming : Bool) (s : Time) :
    deletionArmAnchorTime incoming (deletionArmAnchorTime incoming s) = s := by
  cases incoming <;> simp [deletionArmAnchorTime]

theorem continuous_deletionArmAnchorTime (incoming : Bool) : Continuous (deletionArmAnchorTime incoming) := by
  cases incoming
  · exact reverseTime.continuous
  · exact continuous_id

private def deletionArmProjectedPosition (L : SideLength) (a : Point) : Torus L :=
  fun j ↦ (a j : AddCircle L.val)

/-- Project the chosen lifted leg onto the physical torus, retaining the
canonical time orientation. Outgoing arms read the anchor-oriented lift
in reverse. -/
def deletionArmProjectedLift (L : SideLength) (t : ℝ) (a b : Point) (incoming : Bool)
    (β : Bridge.Noise) : ConfigurationPath 1 L :=
  let γ := bridgeTrajectory ⟨1, L⟩ t
    (((fun j ↦ b j.2 - a j.2), (fun j ↦ β j.2)), fun _ ↦ deletionArmProjectedPosition L a)
  if incoming then γ else γ.comp reverseTime

theorem deletionArmProjectedLift_apply (L : SideLength) (t : ℝ) (a b : Point) (incoming : Bool)
    (β : Bridge.Noise) (s : Time) (i : Fin 1) (j : Fin 3) :
    deletionArmProjectedLift L t a b incoming β s i j =
      (leg t a b β (deletionArmAnchorTime incoming s) j : AddCircle L.val) := by
  have h (q : Time) :
      (a j : AddCircle L.val) + ((((q : ℝ) * (b j - a j) + Real.sqrt (2 * t) * β j q) : ℝ) :
        AddCircle L.val) = (leg t a b β q j : AddCircle L.val) := by
    rw [← AddCircle.coe_add]
    congr 1
    change _ = mean a b q j + Real.sqrt (2 * t) * β j q
    unfold mean
    ring
  cases incoming
  · exact h (reverseTime s)
  · exact h s

theorem measurable_deletionArmProjectedLift (L : SideLength) (t : ℝ) (a b : Point) (incoming : Bool) :
    Measurable (deletionArmProjectedLift L t a b incoming) := by
  have hBranch : Measurable (fun β : Bridge.Noise ↦ bridgeTrajectory ⟨1, L⟩ t
      (((fun j ↦ b j.2 - a j.2), (fun j ↦ β j.2)), fun _ ↦ deletionArmProjectedPosition L a)) :=
    (continuous_bridgeTrajectory ⟨1, L⟩ t).measurable.comp
      ((measurable_const.prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.2)).prodMk measurable_const)
  have hReverse : Continuous (fun γ : ConfigurationPath 1 L ↦ γ.comp reverseTime) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.eval (reverseTime.continuous.comp continuous_snd)
  cases incoming
  · exact hReverse.measurable.comp hBranch
  · exact hBranch

private theorem deletionArmReverseBridge_preserving :
    MeasurePreserving (fun ω : C(Time, ℝ) ↦ ω.comp reverseTime) bridgeLaw bridgeLaw := by
  have hC : Continuous (fun ω : C(Time, ℝ) ↦ ω.comp reverseTime) :=
    (ContinuousMap.compCLM ℝ ℝ reverseTime).continuous
  have hCenter := centerAtEndpoint_preserving
  have hAe : (fun ω : C(Time, ℝ) ↦ (centerAtEndpoint ω).comp reverseTime) =ᵐ[wiener]
      (centerAtEndpoint ∘ reverseIncrements) := by
    filter_upwards [wiener_start_zero] with ω hω
    ext s
    simp only [Function.comp_apply, ContinuousMap.comp_apply, centerAtEndpoint_apply,
      reverseIncrements_apply, reverseTime_one, hω]
    simp only [reverseTime, ContinuousMap.coe_mk]
    ring
  refine ⟨hC.measurable, ?_⟩
  conv_lhs => rw [← hCenter.map_eq]
  rw [Measure.map_map hC.measurable measurable_centerAtEndpoint]
  change wiener.map (fun ω ↦ (centerAtEndpoint ω).comp reverseTime) = _
  rw [Measure.map_congr hAe, ← Measure.map_map measurable_centerAtEndpoint
    reverseIncrements_preserving.measurable, reverseIncrements_preserving.map_eq, hCenter.map_eq]

private def deletionArmReverseNoise (β : Bridge.Noise) : Bridge.Noise := fun j ↦ (β j).comp reverseTime

private theorem deletionArmReverseNoise_preserving :
    MeasurePreserving deletionArmReverseNoise Bridge.law Bridge.law :=
  measurePreserving_pi _ _ (fun _ : Fin 3 ↦ deletionArmReverseBridge_preserving)

private theorem deletionArmProjectedLift_reverse (L : SideLength) (t : ℝ) (a b : Point) (β : Bridge.Noise) :
    deletionArmProjectedLift L t a b false β = deletionArmProjectedLift L t b a true (deletionArmReverseNoise β) := by
  ext s i j
  simp only [deletionArmProjectedLift_apply, deletionArmAnchorTime, Bool.false_eq_true, ↓reduceIte]
  congr 1
  change mean a b (reverseTime s) j + Real.sqrt (2 * t) * β j (reverseTime s) =
    mean b a s j + Real.sqrt (2 * t) * β j (reverseTime s)
  have hs : (reverseTime s : ℝ) = 1 - (s : ℝ) := rfl
  unfold mean
  rw [hs]
  ring

private def deletionArmNoiseReindex : Fin 3 ≃ Fin 1 × Fin 3 where
  toFun j := (0, j)
  invFun j := j.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

private theorem measurePreserving_deletionArmNoiseReindex :
    MeasurePreserving (fun β : CoordinatePaths 1 ↦ fun j : Fin 3 ↦ β (0, j)) (coordinateBridge 1) Bridge.law :=
  measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ bridgeLaw) deletionArmNoiseReindex.symm

private theorem deletionArmDirectGaussian_swap {t : ℝ} (ht : 0 < t) (a b : Point) :
    deletionArmDirectGaussian t (fun j ↦ a j - b j) = deletionArmDirectGaussian t (fun j ↦ b j - a j) := by
  rw [deletionArmDirectGaussian_eq ht, deletionArmDirectGaussian_eq ht]
  have hSum : ∑ j, (a j - b j) ^ 2 = ∑ j, (b j - a j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hSum]

set_option maxHeartbeats 1000000 in
private theorem deletionArmProjectedLift_forward_le (L : SideLength) (t : ℝ) (a b : Point)
    {w : ConfigurationPath 1 L → ℝ≥0∞} (hw : Measurable w) :
    deletionArmDirectGaussian t (fun j ↦ b j - a j) *
        (∫⁻ β, w (deletionArmProjectedLift L t a b true β) ∂Bridge.law) ≤
      bridgeEndpointKernel ⟨1, L⟩ t w ((fun _ ↦ deletionArmProjectedPosition L a),
        (fun _ ↦ deletionArmProjectedPosition L b)) := by
  let B : Box := ⟨1, L⟩
  let p : LabelledEndpoints B := ((fun _ ↦ deletionArmProjectedPosition L a),
    (fun _ ↦ deletionArmProjectedPosition L b))
  let d : ConfigurationDisplacement B := fun j ↦ b j.2 - a j.2
  have hp : displaceConfiguration B p.1 d = p.2 := by
    ext i j
    change (a j : AddCircle L.val) + ((b j - a j : ℝ) : AddCircle L.val) = (b j : AddCircle L.val)
    rw [AddCircle.coe_sub, add_comm, sub_add_cancel]
  obtain ⟨n, hn, _⟩ := existsUnique_windingDisplacement B p d hp
  have hD : displacementPDF B t d = deletionArmDirectGaussian t (fun j ↦ b j - a j) := by
    change (∏ j : Fin 1 × Fin 3, gaussianPDF 0 (2 * t).toNNReal (b j.2 - a j.2)) = _
    rw [Fintype.prod_prod_type, Fin.prod_univ_one]
    rfl
  have hA : bridgeWeightAverage B t w p.1 d =
      ∫⁻ β, w (deletionArmProjectedLift L t a b true β) ∂Bridge.law := by
    let hN := measurePreserving_deletionArmNoiseReindex
    have hW : Measurable (fun β ↦ w (deletionArmProjectedLift L t a b true β)) :=
      hw.comp (measurable_deletionArmProjectedLift L t a b true)
    rw [← hN.map_eq, lintegral_map hW hN.measurable]
    apply lintegral_congr
    intro β
    congr 1
    ext s i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h := ENNReal.le_tsum (f := fun n ↦ displacementPDF B t (windingDisplacement B p n) *
    bridgeWeightAverage B t w p.1 (windingDisplacement B p n)) n
  rwa [hn, hD, hA] at h

/-- The chosen lift's full weighted contribution is one term of the
canonical endpoint sum. Reversing an outgoing lift preserves both its
Gaussian displacement weight and bridge noise law. -/
theorem deletionArmProjectedLift_le_bridgeEndpointKernel (L : SideLength) {t : ℝ} (ht : 0 < t)
    (a b : Point) (incoming : Bool) {w : ConfigurationPath 1 L → ℝ≥0∞} (hw : Measurable w) :
    deletionArmDirectGaussian t (fun j ↦ b j - a j) *
        (∫⁻ β, w (deletionArmProjectedLift L t a b incoming β) ∂Bridge.law) ≤
      bridgeEndpointKernel ⟨1, L⟩ t w
        (canonicalArmEndpoints L (deletionArmProjectedPosition L a) incoming (deletionArmProjectedPosition L b)) := by
  cases incoming
  · have h := deletionArmProjectedLift_forward_le L t b a hw
    rw [deletionArmDirectGaussian_swap ht a b] at h
    simp_rw [deletionArmProjectedLift_reverse L t a b]
    have hW : Measurable (fun β ↦ w (deletionArmProjectedLift L t b a true β)) :=
      hw.comp (measurable_deletionArmProjectedLift L t b a true)
    rw [← lintegral_map hW deletionArmReverseNoise_preserving.measurable,
      deletionArmReverseNoise_preserving.map_eq]
    exact h
  · exact deletionArmProjectedLift_forward_le L t a b hw

end
end BoseEinstein
