import BoseEinstein.StaticProbeRootReplantReduction
import BoseEinstein.DeletionTransportLiftedDirectContribution

/-! The selected Euclidean windings in the physical two-arm root conditional law. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OpenArmFreezeContext
open scoped ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

private def rootLiveArmCoordinate (b : Box) (root : Fin b.particles) :
    (RemainingArm (Frozen root) → CanonicalSubperiodLift b) ≃ᵐ
      CanonicalSubperiodLift b × CanonicalSubperiodLift b :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ CanonicalSubperiodLift b) (subperiodRootArmEquiv b root).symm).trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ CanonicalSubperiodLift b))

private def rootLivePin (b : Box) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (x : Torus b.side) (d : Fin 2) :
    LabelledEndpoints (b.withParticles 1) :=
  (fun _ ↦ staticProbeRootAnchor b τ σ root e.1.1 d, fun _ ↦ x)

private def rootLiveTag (b : Box) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (d : Fin 2) :
    Fin b.particles × Fin 2 :=
  subperiodCanonicalAnchorTag τ σ (root, d)

private def rootLivePinnedLaw (b : Box) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (x : Torus b.side) (d : Fin 2) :
    Measure (CanonicalSubperiodLift b) :=
  openArmTaggedLiftedPinnedKernel (rootLiveTag b τ σ root d) b.side hr (rootLivePin b τ σ root e x d)

private theorem rootLivePinnedLaw_isProbability (b : Box) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (x : Torus b.side) (d : Fin 2) :
    IsProbabilityMeasure (rootLivePinnedLaw b hr τ σ root e x d) := by
  unfold rootLivePinnedLaw
  infer_instance

set_option maxHeartbeats 800000 in
private theorem measurePreserving_rootLiveArmCoordinate (b : Box) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (x : Torus b.side) :
    MeasurePreserving (rootLiveArmCoordinate b root)
      (staticProbeRemainingArmKernel b hr τ σ (Frozen root) (e, fun _ ↦ x))
      ((rootLivePinnedLaw b hr τ σ root e x 0).prod (rootLivePinnedLaw b hr τ σ root e x 1)) := by
  let F := Frozen root
  let q := ((splitCanonicalSubperiodFrozenMarks b F).symm (e, fun _ ↦ x)).1
  let μ (j : RemainingArm F) := canonicalSubperiodLiftKernel b hr τ σ j.val q
  let θ := subperiodRootArmEquiv b root
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ CanonicalSubperiodLift b) θ.symm
  change MeasurePreserving _ (Measure.pi μ) _
  have hμ (j : RemainingArm F) : IsFiniteMeasure (μ j) := inferInstanceAs
    (IsFiniteMeasure (canonicalSubperiodLiftKernel b hr τ σ j.val q))
  have h (d : Fin 2) : μ (θ d) = rootLivePinnedLaw b hr τ σ root e x d := by
    unfold μ canonicalSubperiodLiftKernel
    rw [Kernel.comap_apply, subperiodOuterArmEndpoint_canonical]
    have hx : q.1.2 root = x := by
      change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
        (fun i ↦ i ∈ F)).symm (e.1.2, fun _ ↦ x) root = _
      simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, F]
    change (openArmTaggedLiftedPinnedKernel (rootLiveTag b τ σ root d) b.side hr)
        (fun _ ↦ staticProbeRootAnchor b τ σ root e.1.1 d, fun _ ↦ q.1.2 root) = _
    rw [hx]
    rfl
  have hE : MeasurePreserving E (Measure.pi μ) (Measure.pi fun d ↦ μ (θ d)) :=
    (measurePreserving_piCongrLeft μ θ).symm
      (MeasurableEquiv.piCongrLeft (fun _ : RemainingArm F ↦ CanonicalSubperiodLift b) θ)
  have hP (d : Fin 2) : IsProbabilityMeasure (rootLivePinnedLaw b hr τ σ root e x d) :=
    rootLivePinnedLaw_isProbability b hr τ σ root e x d
  have hS (d : Fin 2) : SigmaFinite (rootLivePinnedLaw b hr τ σ root e x d) :=
    @IsFiniteMeasure.toSigmaFinite _ _ _ ⟨(hP d).measure_univ.symm ▸ ENNReal.one_lt_top⟩
  have hρ : (Measure.pi fun d ↦ μ (θ d)) = Measure.pi (rootLivePinnedLaw b hr τ σ root e x) :=
    congrArg Measure.pi (funext h)
  rw [hρ] at hE
  exact (measurePreserving_piFinTwo (rootLivePinnedLaw b hr τ σ root e x)).comp hE

private def rootDirectLift (b : Box) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2) (y : Point) (β : Bridge.Noise) :
    CanonicalSubperiodLift b :=
  (rootLiveTag b τ σ root d, localTorusPositionLift b.side (staticProbeRootAnchor b τ σ root e.1.1 d), y, β)

private theorem measurable_rootDirectLift (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2) (y : Point) :
    Measurable (rootDirectLift b τ σ root e d y) :=
  measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- The Gaussian density of the chosen lift running from the true anchor to the proposed root. -/
def staticProbeRootDirectGaussian (b : Box) (r : ℝ) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2) (y : Point) : ℝ≥0∞ :=
  deletionArmDirectGaussian r (fun j ↦ y j -
    localTorusPositionLift b.side (staticProbeRootAnchor b τ σ root e.1.1 d) j)

/-- Two independent Euclidean bridge noises, inserted into the physical live arm coordinates. -/
def staticProbeRootDirectSample (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (e : SubperiodFrozenMarkExterior b (Frozen root)) (y₀ y₁ : Point)
    (β : Bridge.Noise × Bridge.Noise) : RemainingArm (Frozen root) → CanonicalSubperiodLift b :=
  (rootLiveArmCoordinate b root).symm
    (rootDirectLift b τ σ root e 0 y₀ β.1, rootDirectLift b τ σ root e 1 y₁ β.2)

private theorem rootDirectMeasure_le (b : Box) {r : ℝ} (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2)
    (x : Torus b.side) (y : Point) (hy : localTorusPositionProject b.side y = x) :
    staticProbeRootDirectGaussian b r τ σ root e d y • (Bridge.law.map (rootDirectLift b τ σ root e d y)) ≤
      freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 d) x •
        rootLivePinnedLaw b hr τ σ root e x d := by
  apply Measure.le_iff.mpr
  intro s hs
  let f := s.indicator (fun _ : CanonicalSubperiodLift b ↦ (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have h := openArmTaggedLiftedPinnedKernel_directContribution_le
    (rootLiveTag b τ σ root d) b.side hr (rootLivePin b τ σ root e x d) y hy hf
  change staticProbeRootDirectGaussian b r τ σ root e d y * (∫⁻ β, f (rootDirectLift b τ σ root e d y β)
      ∂Bridge.law) ≤ freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 d) x *
      ∫⁻ a, f a ∂rootLivePinnedLaw b hr τ σ root e x d at h
  rw [← lintegral_map hf (measurable_rootDirectLift b τ σ root e d y), lintegral_indicator_const hs,
    lintegral_indicator_const hs, one_mul, one_mul] at h
  exact h

set_option maxHeartbeats 1250000 in
/-- The two chosen Euclidean windings are both terms of the actual conditional arm integral. -/
theorem staticProbeRootDirectContribution_le (b : Box) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (x : Torus b.side)
    (y₀ y₁ : Point) (hy₀ : localTorusPositionProject b.side y₀ = x)
    (hy₁ : localTorusPositionProject b.side y₁ = x)
    {f : (RemainingArm (Frozen root) → CanonicalSubperiodLift b) → ℝ≥0∞} (hf : Measurable f) :
    (staticProbeRootDirectGaussian b r τ σ root e 0 y₀ * staticProbeRootDirectGaussian b r τ σ root e 1 y₁) *
      (∫⁻ β, f (staticProbeRootDirectSample b τ σ root e y₀ y₁ β) ∂Bridge.law.prod Bridge.law) ≤
      (freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 0) x *
        freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 1) x) *
      ∫⁻ a, f a ∂staticProbeRemainingArmKernel b hr τ σ (Frozen root) (e, fun _ ↦ x) := by
  let E := rootLiveArmCoordinate b root
  let μ := Bridge.law
  let g₀ := rootDirectLift b τ σ root e 0 y₀
  let g₁ := rootDirectLift b τ σ root e 1 y₁
  let ν₀ := rootLivePinnedLaw b hr τ σ root e x 0
  let ν₁ := rootLivePinnedLaw b hr τ σ root e x 1
  let D := staticProbeRootDirectGaussian b r τ σ root e 0 y₀ * staticProbeRootDirectGaussian b r τ σ root e 1 y₁
  let K := freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 0) x *
    freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 1) x
  let J := staticProbeRemainingArmKernel b hr τ σ (Frozen root) (e, fun _ ↦ x)
  let W := f ∘ E.symm
  have hW : Measurable W := hf.comp E.symm.measurable
  have h₀ : Measurable g₀ := measurable_rootDirectLift b τ σ root e 0 y₀
  have h₁ : Measurable g₁ := measurable_rootDirectLift b τ σ root e 1 y₁
  have hν₀ : IsProbabilityMeasure ν₀ := rootLivePinnedLaw_isProbability b hr τ σ root e x 0
  have hν₁ : IsProbabilityMeasure ν₁ := rootLivePinnedLaw_isProbability b hr τ σ root e x 1
  have hFin : IsFiniteMeasure (freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 1) x • ν₁) :=
    ν₁.smul_finite (freeTorusHeatKernel_ne_top b.side hr _ _)
  have hDom := Measure.prod_mono (rootDirectMeasure_le b hr τ σ root e 0 x y₀ hy₀)
    (rootDirectMeasure_le b hr τ σ root e 1 x y₁ hy₁)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul] at hDom
  change D • (μ.map g₀).prod (μ.map g₁) ≤ K • ν₀.prod ν₁ at hDom
  rw [Measure.map_prod_map μ μ h₀ h₁] at hDom
  have h := lintegral_mono' (f := W) (g := W) hDom (fun _ ↦ le_rfl)
  rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
    lintegral_map hW (h₀.prodMap h₁)] at h
  have hE : MeasurePreserving E J (ν₀.prod ν₁) := measurePreserving_rootLiveArmCoordinate b hr τ σ root e x
  rw [← hE.map_eq, lintegral_map hW E.measurable] at h
  change D * (∫⁻ β, W (Prod.map g₀ g₁ β) ∂μ.prod μ) ≤ K * (∫⁻ a, f a ∂J)
  simpa only [W, Function.comp_apply, MeasurableEquiv.symm_apply_apply] using h

end
end BoseEinstein
