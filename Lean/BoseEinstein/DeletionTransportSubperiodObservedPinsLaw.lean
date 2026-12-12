import BoseEinstein.DeletionTransportSubperiodObservedPins
import BoseEinstein.OpenArmSubperiodCutoffLaw

/-! # Observed frozen pins under the closed and split reference laws -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.Wiener

noncomputable section

variable {b : Box} {Ω : Type*} [MeasurableSpace Ω]

/-- Every measured frozen coordinate has its observed tag and its two
observed physical pins under the product of the actual pinned kernels. -/
theorem SubperiodObservedFrozenPins.ae_of_taggedPinned
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) (ω : Ω)
    (ht : 0 < D.duration) (pin : FrozenArm F → LabelledEndpoints ⟨1, b.side⟩)
    (hAnchor : ∀ i, (pin i).1 0 = D.anchorPosition ω (subperiodCanonicalAnchorTag τ σ i.val))
    (hMark : ∀ i, (pin i).2 0 = D.markPosition ω i.val.1 i.val.2) :
    ∀ᵐ z ∂Measure.pi (fun i : FrozenArm F ↦
      openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ i.val) b.side ht (pin i)),
      SubperiodObservedFrozenPins D τ σ F (ω, z) := by
  let K (i : FrozenArm F) :=
    openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ i.val) b.side ht (pin i)
  let read (s : Time) (a : CanonicalSubperiodLift b) :=
    openArmPinnedSamplePath b.side D.duration a.2 s 0
  have hRead (s : Time) : Measurable (read s) :=
    (measurable_pi_apply 0).comp ((continuous_eval_const s).measurable.comp
      ((measurable_openArmPinnedSamplePath b.side D.duration).comp measurable_snd))
  let fits (i : FrozenArm F) (a : CanonicalSubperiodLift b) :=
    a.1 = subperiodCanonicalAnchorTag τ σ i.val ∧
    read 0 a = D.anchorPosition ω (subperiodCanonicalAnchorTag τ σ i.val) ∧
    read 1 a = D.markPosition ω i.val.1 i.val.2
  have hFits (i : FrozenArm F) : ∀ᵐ a ∂K i, fits i a := by
    let tag := subperiodCanonicalAnchorTag τ σ i.val
    have hMeas : MeasurableSet {a : CanonicalSubperiodLift b | fits i a} :=
      (measurableSet_eq_fun measurable_fst measurable_const).inter
        ((measurableSet_eq_fun (hRead 0) measurable_const).inter
          (measurableSet_eq_fun (hRead 1) measurable_const))
    change ∀ᵐ a ∂openArmTaggedLiftedPinnedKernel tag b.side ht (pin i), fits i a
    rw [openArmTaggedLiftedPinnedKernel, Kernel.map_apply _ measurable_prodMk_left]
    apply (ae_map_iff (measurable_prodMk_left (x := tag)).aemeasurable hMeas).mpr
    filter_upwards [openArmLiftedPinnedKernel_pins_ae b.side ht (pin i),
      openArmLiftedPinnedKernel_noise_endpoints_ae b.side ht (pin i)] with a ha hn
    refine ⟨rfl, ?_, ?_⟩
    · have hLeg : leg D.duration a.1 a.2.1 a.2.2 0 = a.1 := by
        funext k
        simp [leg, mean, (hn k).1]
      change openArmPinnedSamplePath b.side D.duration a 0 0 = _
      rw [openArmPinnedSamplePath_apply, hLeg, ha.1, hAnchor]
    · have hLeg : leg D.duration a.1 a.2.1 a.2.2 1 = a.2.1 := by
        funext k
        simp [leg, mean, (hn k).2]
      change openArmPinnedSamplePath b.side D.duration a 1 0 = _
      rw [openArmPinnedSamplePath_apply, hLeg, ha.2, hMark]
  have hAll : ∀ᵐ z ∂Measure.pi K, ∀ i, fits i (z i) := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval K i).ae (hFits i)
  filter_upwards [hAll] with z hz
  exact ⟨fun i ↦ (hz i).1, fun i ↦ (hz i).1.symm ▸ (hz i).2.1, fun i ↦ (hz i).2.2⟩

section Canonical

variable (b) {t : ℝ} (ht : 0 < t) (τ σ : Equiv.Perm (Fin b.particles))
  (F : Finset (Fin b.particles)) (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

/-- The actual closed frozen array satisfies the observed pin conditions
at any exterior record. -/
theorem canonicalSubperiodObservedFrozenPins_ae (ω : SubperiodOuterRecord b) :
    let D := canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
    ∀ᵐ z ∂Measure.pi (fun i : FrozenArm F ↦ canonicalSubperiodLiftKernel b ht τ σ i.val ω),
      SubperiodObservedFrozenPins D τ σ F (ω, z) := by
  intro D
  let pin (i : FrozenArm F) := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) i.val ω
  apply SubperiodObservedFrozenPins.ae_of_taggedPinned D τ σ F ω ht pin
  · intro i
    unfold pin
    rw [subperiodOuterArmEndpoint_canonical]
    rfl
  · intro i
    unfold pin
    rw [subperiodOuterArmEndpoint_canonical]
    rfl

/-- The actual frozen array with a split root also satisfies the observed
pin conditions at any exterior record. -/
theorem subperiodSplitObservedFrozenPins_ae (root : Fin b.particles) (x y : Torus b.side)
    (ω : SubperiodSplitRecord b root) :
    let D := subperiodSplitFreezeData b root x y t radius regularity clearance anchorCap visitorCap
    ∀ᵐ z ∂Measure.pi (fun i : FrozenArm F ↦ subperiodSplitLiftedKernel b ht root τ σ x y i.val ω),
      SubperiodObservedFrozenPins D τ σ F (ω, z) := by
  intro D
  let pin (i : FrozenArm F) := subperiodSplitArmPins b root τ σ x y i.val ω
  apply SubperiodObservedFrozenPins.ae_of_taggedPinned D τ σ F ω ht pin
  · intro i
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    rfl
  · intro i
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    rfl

end Canonical

end
end BoseEinstein
