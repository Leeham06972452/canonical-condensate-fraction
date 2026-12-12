import BoseEinstein.DeletionTransportMutualArmDeficit

/-! # The mutual deficit bound in the canonical endpoint model -/

namespace BoseEinstein.OpenArmCanonicalInteractionData

open Filter MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open scoped ENNReal

noncomputable section

variable {L : SideLength} {I V E F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
variable (m : OpenArmCanonicalInteractionData L V E F) (interaction : Interaction)

/-- At fixed endpoints, the allowed individual paths in the canonical model. -/
def deletionArmGoodPaths (v : V) (p : LabelledEndpoints ⟨1, L⟩) : Set (ConfigurationPath 1 L) :=
  (fun γ ↦ (p, γ)) ⁻¹' m.good v

omit [Fintype V] [Fintype F] in
theorem measurableSet_deletionArmGoodPaths (v : V) (p : LabelledEndpoints ⟨1, L⟩) :
    MeasurableSet (m.deletionArmGoodPaths v p) :=
  (m.measurable_good v).preimage measurable_prodMk_left

omit [Fintype V] in
theorem individualWeight_eq_zero_of_notMem_deletionArmGoodPaths (v : V)
    (p : LabelledEndpoints ⟨1, L⟩) (γ : ConfigurationPath 1 L)
    (hγ : γ ∉ m.deletionArmGoodPaths v p) : m.individualWeight interaction v (p, γ) = 0 := by
  change (p, γ) ∉ m.good v at hγ
  simp only [individualWeight, openArmCanonicalBathWeight, indicator_of_notMem hγ, zero_mul]

set_option maxHeartbeats 1000000 in
/-- Under the canonical endpoint model, the expectation of one edge deficit
uses only the two independent normalized one-arm laws of that edge. -/
theorem integral_edgeDeficit_eq_weightedPinnedPathKernel_prod (pair : V → I) (anchor : V → Torus L)
    (incoming : V → Bool) (duration : V → ℝ) (ht : ∀ v, 0 < duration v) (u : I → Torus L) (e : E)
    (hDistinct : (m.firstArm e : V) ≠ (m.secondArm e : V)) :
    let p (v : V) := canonicalArmEndpoints L (anchor v) (incoming v) (u (pair v))
    let ν (v : V) := weightedPinnedPathKernel ⟨1, L⟩ (ht v) (m.measurable_individualWeight interaction v) (p v)
    (∫ a, m.edgeDeficit interaction e (fun v ↦ a v.val)
        ∂(m.endpointModel interaction pair anchor incoming duration ht).sample u) =
      ∫ γ, openArmCanonicalPairDeficit L interaction (m.pairTimes e).overlap (m.pairTimes e).phase γ
        ∂(ν (m.firstArm e).val).prod (ν (m.secondArm e).val) := by
  intro p ν
  let v₁ := (m.firstArm e).val
  let v₂ := (m.secondArm e).val
  let φ (a : V → ConfigurationPath 1 L) := (a v₁, a v₂)
  let D := openArmCanonicalPairDeficit L interaction (m.pairTimes e).overlap (m.pairTimes e).phase
  have hLaw : (m.endpointModel interaction pair anchor incoming duration ht).sample u = Measure.pi ν :=
    m.endpointModel_sample interaction pair anchor incoming duration ht u
  have hν (v : V) : IsProbabilityMeasure (ν v) :=
    (weightedPinnedPathKernel_isMarkov ⟨1, L⟩ (ht v)
      (m.measurable_individualWeight interaction v)).isProbabilityMeasure (p v)
  have hEval (v : V) : Measurable (fun a : V → ConfigurationPath 1 L ↦ a v) := measurable_pi_apply v
  have hIndep : iIndepFun (fun (v : V) (a : V → ConfigurationPath 1 L) ↦ a v) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hMap : (Measure.pi ν).map φ = (ν v₁).prod (ν v₂) := by
    rw [(hIndep.indepFun hDistinct).map_prod_eq_prod_map_map (hEval v₁).aemeasurable (hEval v₂).aemeasurable,
      (measurePreserving_eval ν v₁).map_eq, (measurePreserving_eval ν v₂).map_eq]
  have hφ : Measurable φ := (hEval v₁).prodMk (hEval v₂)
  have := (m.pairTimes e).sfinite_phase
  have hD : Measurable D := measurable_openArmCanonicalPairDeficit L interaction
    (m.pairTimes e).closed_overlap (m.pairTimes e).phase
  rw [hLaw, ← hMap, integral_map hφ.aemeasurable hD.aestronglyMeasurable]
  rfl

set_option maxHeartbeats 1000000 in
/-- The physical edge mean used by the positive expansion is bounded by
the pin-buffer mesh estimate whenever both individual kernels retain at
least half their free endpoint weight. -/
theorem integral_endpointModel_edgeDeficit_le {J : Type*} [Fintype J]
    (pair : V → I) (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (ht : ∀ v, 0 < duration v) (u : I → Torus L) (e : E)
    (hDistinct : (m.firstArm e : V) ≠ (m.secondArm e : V))
    (z : Torus L) {R δ b : ℝ} (hSide : 2 * R ≤ L.val / 2)
    (hPhase : ∀ᵐ τ ∂(m.pairTimes e).phase, ∃ n, τ ∈ (m.pairTimes e).overlap n)
    (q : J → Time × Time) (hδ : 0 ≤ δ) (hb : 0 < b)
    (hVar : ∀ j, b ≤ (legVariance (duration (m.firstArm e).val) (q j).1 : ℝ) ∨
      b ≤ (legVariance (duration (m.secondArm e).val) (q j).2 : ℝ)) :
    let v₁ := (m.firstArm e).val
    let v₂ := (m.secondArm e).val
    let p (v : V) := canonicalArmEndpoints L (anchor v) (incoming v) (u (pair v))
    let good (v : V) := m.deletionArmGoodPaths v (p v)
    (∀ v : m.ends e, bridgeEndpointKernel ⟨1, L⟩ (duration v) (fun _ ↦ 1) (p v) * (2 : ℝ≥0∞)⁻¹ ≤
      bridgeEndpointKernel ⟨1, L⟩ (duration v) (fun γ ↦ m.individualWeight interaction v (p v, γ)) (p v)) →
    (∀ v : m.ends e, good v ⊆ deletionArmConfined L z R) →
    ((good v₁ ×ˢ good v₂) ∩ openArmCanonicalContact L (m.pairTimes e).overlap (confinementRange interaction) ⊆
      ⋃ j, deletionArmPairBall L (q j) δ) →
    (∫ a, m.edgeDeficit interaction e (fun v ↦ a v.val)
        ∂(m.endpointModel interaction pair anchor incoming duration ht).sample u) ≤
      (Fintype.card J : ℝ) * (2 * (2 * δ * (Real.sqrt (2 * Real.pi * b))⁻¹) ^ 3) := by
  intro v₁ v₂ p good hFraction hRoom hCover
  have hMean (v : m.ends e) :
      (2 : ℝ≥0∞)⁻¹ ≤ pinnedPathWeightMean ⟨1, L⟩ (duration v) (m.individualWeight interaction v) (p v) :=
    pinnedPathWeightMean_half_le_of_lowerKernel (ht v) (m.measurable_individualWeight interaction v) (p v)
      (hFraction v)
  rw [m.integral_edgeDeficit_eq_weightedPinnedPathKernel_prod interaction pair anchor incoming duration ht u e hDistinct]
  exact integral_weightedPinnedPathKernel_mutualDeficit_le (ht v₁) (ht v₂) (p v₁) (p v₂)
    (m.measurable_individualWeight interaction v₁) (m.measurable_individualWeight interaction v₂)
    (fun γ ↦ m.individualWeight_le_one interaction v₁ (p v₁, γ))
    (fun γ ↦ m.individualWeight_le_one interaction v₂ (p v₂, γ)) (hMean (m.firstArm e)) (hMean (m.secondArm e))
    z hSide (good v₁) (good v₂) (m.measurableSet_deletionArmGoodPaths v₁ (p v₁))
    (m.measurableSet_deletionArmGoodPaths v₂ (p v₂)) (hRoom (m.firstArm e)) (hRoom (m.secondArm e))
    (m.individualWeight_eq_zero_of_notMem_deletionArmGoodPaths interaction v₁ (p v₁))
    (m.individualWeight_eq_zero_of_notMem_deletionArmGoodPaths interaction v₂ (p v₂))
    interaction (m.pairTimes e) hPhase q hδ hb hVar hCover

end
end BoseEinstein.OpenArmCanonicalInteractionData
