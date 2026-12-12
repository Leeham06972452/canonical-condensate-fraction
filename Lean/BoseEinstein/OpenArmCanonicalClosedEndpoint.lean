import BoseEinstein.OpenArmCanonicalEndpointModel

/-! # The closed endpoint density with canonical arm factors -/

namespace BoseEinstein.OpenArmCanonicalInteractionData

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {L : SideLength} {I V E F : Type*} [DecidableEq V] [Fintype F]
variable (m : OpenArmCanonicalInteractionData L V E F) (v : Interaction)

/-- The unnormalized endpoint factor for a single accepted arm. -/
def armEndpointFactor (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (j : V) (x : Torus L) : ℝ≥0∞ :=
  let p := canonicalArmEndpoints L (anchor j) (incoming j) x
  bridgeEndpointKernel ⟨1, L⟩ (duration j) (fun ω ↦ m.individualWeight v j (p, ω)) p

theorem measurable_armEndpointFactor (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (ht : ∀ j, 0 < duration j) (j : V) :
    Measurable (m.armEndpointFactor v anchor incoming duration j) := by
  have hEq : m.armEndpointFactor v anchor incoming duration j = fun x ↦
      let p := canonicalArmEndpoints L (anchor j) (incoming j) x
      bridgeEndpointKernel ⟨1, L⟩ (duration j) (fun _ ↦ 1) p *
        pinnedPathWeightMean ⟨1, L⟩ (duration j) (m.individualWeight v j) p := by
    funext x
    exact bridgeEndpointKernel_eq_mul_pinnedPathWeightMean ⟨1, L⟩ (ht j)
      (m.measurable_individualWeight v j) _
  rw [hEq]
  exact ((measurable_bridgeEndpointKernel ⟨1, L⟩ (duration j) measurable_const).mul
    (measurable_pinnedPathWeightMean ⟨1, L⟩ (ht j) (m.measurable_individualWeight v j))).comp
    (measurable_canonicalArmEndpoints L (anchor j) (incoming j))

/-- The unnormalized weighted pinned measure factors into the endpoint density
and the canonical arm path probability, including at zero-weight endpoints. -/
theorem armEndpointFactor_smul_pathKernel (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (ht : ∀ j, 0 < duration j) (j : V) (x : Torus L) :
    let p := canonicalArmEndpoints L (anchor j) (incoming j) x
    let w := m.individualWeight v j
    m.armEndpointFactor v anchor incoming duration j x •
        canonicalOneArmPathKernel L (ht j) (anchor j) (incoming j) (m.measurable_individualWeight v j) x =
      bridgeEndpointKernel ⟨1, L⟩ (duration j) (fun _ ↦ 1) p •
        (freePinnedPathLaw ⟨1, L⟩ (duration j) p).withDensity (fun ω ↦ w (p, ω)) := by
  intro p w
  rw [canonicalOneArmPathKernel, Kernel.comap_apply]
  exact bridgeEndpointKernel_smul_weightedPinnedPathKernel ⟨1, L⟩ (ht j)
    (m.measurable_individualWeight v j) (m.individualWeight_le_one v j) p

variable [Fintype V]

/-- At fixed mark positions the product of unnormalized weighted canonical
pinning measures is the normalized arm sampling law scaled by all endpoint
factors. -/
theorem endpointModel_smul_sample_eq_product (pair : V → I) (anchor : V → Torus L)
    (incoming : V → Bool) (duration : V → ℝ) (ht : ∀ j, 0 < duration j) (u : I → Torus L) :
    (∏ j, m.armEndpointFactor v anchor incoming duration j (u (pair j))) •
        (m.endpointModel v pair anchor incoming duration ht).sample u =
      Measure.pi (fun j ↦
        let p := canonicalArmEndpoints L (anchor j) (incoming j) (u (pair j))
        bridgeEndpointKernel ⟨1, L⟩ (duration j) (fun _ ↦ 1) p •
          (freePinnedPathLaw ⟨1, L⟩ (duration j) p).withDensity (fun ω ↦ m.individualWeight v j (p, ω))) := by
  let p (j : V) := canonicalArmEndpoints L (anchor j) (incoming j) (u (pair j))
  let c (j : V) := m.armEndpointFactor v anchor incoming duration j (u (pair j))
  let κ (j : V) := canonicalOneArmPathKernel L (ht j) (anchor j) (incoming j)
    (m.measurable_individualWeight v j) (u (pair j))
  have (j : V) : IsProbabilityMeasure (κ j) := inferInstanceAs
    (IsProbabilityMeasure (canonicalOneArmPathKernel L (ht j) (anchor j) (incoming j)
      (m.measurable_individualWeight v j) (u (pair j))))
  have (j : V) : IsFiniteMeasure (c j • κ j) := by
    obtain ⟨B, hB, hBound⟩ := bridgeEndpointKernel_bounded ⟨1, L⟩ (ht j)
      (fun ω ↦ m.individualWeight_le_one v j (p j, ω))
    constructor
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact (hBound (p j)).trans_lt hB.lt_top
  have hFactor (j : V) :
      bridgeEndpointKernel ⟨1, L⟩ (duration j) (fun _ ↦ 1) (p j) •
        (freePinnedPathLaw ⟨1, L⟩ (duration j) (p j)).withDensity (fun ω ↦ m.individualWeight v j (p j, ω)) =
      c j • κ j := (m.armEndpointFactor_smul_pathKernel v anchor incoming duration ht j (u (pair j))).symm
  change (∏ j, c j) • (m.endpointModel v pair anchor incoming duration ht).sample u = _
  rw [m.endpointModel_sample v pair anchor incoming duration ht u]
  change (∏ j, c j) • Measure.pi κ = Measure.pi (fun j ↦
    bridgeEndpointKernel ⟨1, L⟩ (duration j) (fun _ ↦ 1) (p j) •
      (freePinnedPathLaw ⟨1, L⟩ (duration j) (p j)).withDensity (fun ω ↦ m.individualWeight v j (p j, ω)))
  simp only [hFactor]
  symm
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  simp only [Measure.smul_apply, smul_eq_mul]

/-- The factor on closed endpoints before including mutual interactions of
the free arms. The allowed set supplies the phase-zero exclusions. -/
def closedEndpointBase (pair : V → I) (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (allowed : Set (I → Torus L)) : (I → Torus L) → ℝ≥0∞ :=
  allowed.indicator fun u ↦ ∏ j, m.armEndpointFactor v anchor incoming duration j (u (pair j))

theorem measurable_closedEndpointBase (pair : V → I) (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (ht : ∀ j, 0 < duration j) {allowed : Set (I → Torus L)}
    (hAllowed : MeasurableSet allowed) : Measurable (m.closedEndpointBase v pair anchor incoming duration allowed) :=
  (Finset.measurable_prod _ (fun j _ ↦
    (m.measurable_armEndpointFactor v anchor incoming duration ht j).comp
      (measurable_pi_apply (pair j)))).indicator hAllowed

/-- With the bath and pairing fixed, forgetting the positive-expansion selection
gives the product of canonical one-arm endpoint factors times the canonical physical
pair weights integrated under the corresponding pinned arm laws. -/
theorem map_augmentedClosedMeasure_canonical [DecidableEq E]
    (ν : Measure (I → Torus L)) (pair : V → I) (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (ht : ∀ j, 0 < duration j) {allowed : Set (I → Torus L)}
    (hAllowed : MeasurableSet allowed) (Δ : ℕ) (hEnds : ∀ e ∈ m.edges, (m.ends e).card = 2)
    (hDegree : ∀ j, (m.edges.filter fun e ↦ j ∈ m.ends e).card ≤ Δ)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (Δ + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3) :
    let model := m.endpointModel v pair anchor incoming duration ht
    let base := m.closedEndpointBase v pair anchor incoming duration allowed
    (∀ u e, e ∈ m.edges → (∫ a, m.edgeDeficit v e (fun j ↦ a j.val) ∂model.sample u) ≤ ε) →
    (model.augmentedClosedMeasure ν q base).map Prod.snd = ν.withDensity (fun u ↦ base u *
      ENNReal.ofReal (∫ a, ∏ e ∈ m.edges, openArmCanonicalPairWeight L v (m.pairTimes e).overlap
        (m.pairTimes e).phase (a (m.firstArm e).val, a (m.secondArm e).val) ∂model.sample u)) := by
  intro model base hMean
  have h := model.augmentedClosedMeasure_map_snd ν base
    (m.measurable_closedEndpointBase v pair anchor incoming duration ht hAllowed)
    Δ hEnds hDegree hε hq hq₁ hScale hqSmall hMean
  refine h.trans (congrArg (ν.withDensity) (funext fun u ↦ ?_))
  rw [m.endpointModel_interactionWeight v pair anchor incoming duration ht u]

end
end BoseEinstein.OpenArmCanonicalInteractionData
