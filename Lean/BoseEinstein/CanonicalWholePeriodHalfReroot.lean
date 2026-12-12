import BoseEinstein.OpenArmWholePeriodElementaryLaw
import BoseEinstein.HalfPeriodExchangeability
import BoseEinstein.OpenArmSubperiodPhysicalPieces

/-! Moving the origin of the physical whole-period slot law by a half period. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere MarkedSegment
open scoped ENNReal

open private interactionPathWeight_relabel from BoseEinstein.HalfPeriodExchangeability

noncomputable section

/-- At the shifted origin the midpoint labels become the phase-zero
labels, while the other cut uses the old closing permutation. -/
def wholePeriodHalfRerootEndpoints (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    LabelledEndpoints b ≃ᵐ LabelledEndpoints b :=
  MeasurableEquiv.prodComm.trans
    ((relabelConfiguration b σ).prodCongr (MeasurableEquiv.refl _))

@[simp] theorem wholePeriodHalfRerootEndpoints_apply (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (e : LabelledEndpoints b) : wholePeriodHalfRerootEndpoints b σ e = (relabelConfiguration b σ e.2, e.1) := rfl

/-- Read each new slot at the following old half-period slot. -/
def wholePeriodHalfRerootPaths (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    WholePeriodPathArray b ≃ᵐ WholePeriodPathArray b :=
  MeasurableEquiv.piCongrLeft (fun _ : Bool × Fin b.particles ↦ ConfigurationPath 1 b.side)
    (wholePeriodHalfStep σ (Equiv.refl _) (Equiv.refl _)).symm

@[simp] theorem wholePeriodHalfRerootPaths_apply (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (a : WholePeriodPathArray b) (s : Bool × Fin b.particles) :
    wholePeriodHalfRerootPaths b σ a s = a (wholePeriodHalfStep σ (Equiv.refl _) (Equiv.refl _) s) := by
  simp [wholePeriodHalfRerootPaths, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

theorem wholePeriodSlotEndpoints_halfReroot (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (e : LabelledEndpoints b) (s : Bool × Fin b.particles) :
    wholePeriodSlotEndpoints b (Equiv.refl _) σ (wholePeriodHalfRerootEndpoints b σ e) s =
      wholePeriodSlotEndpoints b (Equiv.refl _) σ e (wholePeriodHalfStep σ (Equiv.refl _) (Equiv.refl _) s) := by
  rcases s with ⟨c, i⟩
  cases c
  · change wholePeriodSlotEndpoints b (Equiv.refl _) σ (wholePeriodHalfRerootEndpoints b σ e) (false, i) =
      wholePeriodSlotEndpoints b (Equiv.refl _) σ e (true, σ i)
    rw [wholePeriodSlotEndpoints_false, wholePeriodSlotEndpoints_true]
    ext h <;> simp [openArmSingletonEndpoints]
  · change wholePeriodSlotEndpoints b (Equiv.refl _) σ (wholePeriodHalfRerootEndpoints b σ e) (true, i) =
      wholePeriodSlotEndpoints b (Equiv.refl _) σ e (false, i)
    rw [wholePeriodSlotEndpoints_true, wholePeriodSlotEndpoints_false]
    ext h <;> simp [openArmSingletonEndpoints]

private theorem wholePeriodChronologicalInteraction_halfReroot (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (a : WholePeriodPathArray b) :
    wholePeriodChronologicalInteraction b v t (wholePeriodHalfRerootPaths b σ a) =
      wholePeriodChronologicalInteraction b v t a := by
  let E := openArmSingletonPathEquiv b
  have hTrue : (fun i ↦ wholePeriodHalfRerootPaths b σ a (true, i)) = fun i ↦ a (false, i) := by
    funext i
    rw [wholePeriodHalfRerootPaths_apply]
    rfl
  have hFalse : E.symm (fun i ↦ wholePeriodHalfRerootPaths b σ a (false, i)) =
      relabelPath b σ (E.symm (fun i ↦ a (true, i))) := by
    apply ContinuousMap.ext
    intro s
    funext i
    simp only [E, openArmSingletonPathEquiv_symm_apply, wholePeriodHalfRerootPaths_apply,
      relabelPath_apply, relabelConfiguration_apply]
    rfl
  unfold wholePeriodChronologicalInteraction
  rw [hTrue, hFalse, interactionPathWeight_relabel, mul_comm]

/-- The fixed-permutation chronological two-cut law is unchanged by a
half-period shift of its endpoint and path arrays. -/
theorem lintegral_fixedTwoCutLoopMeasure_halfReroot (b : Box) (v : Interaction)
    (d : {t : ℝ // 0 < t}) (σ : Equiv.Perm (Fin b.particles))
    {f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞} (hf : Measurable f) :
    let e := wholePeriodHalfRerootEndpoints b σ
    let a := wholePeriodHalfRerootPaths b σ
    let P := fixedTwoCutChronologicalPaths b d (Equiv.refl _) σ
    let μ := fixedTwoCutLoopMeasure b v d.val (Equiv.refl _) σ
    (∫⁻ p, f (e (P p).1, a (P p).2) ∂μ) = ∫⁻ p, f (P p) ∂μ := by
  intro e a P μ
  let R := e.prodCongr a
  let H (z : LabelledEndpoints b) (s : Bool × Fin b.particles) :=
    wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d (wholePeriodSlotEndpoints b (Equiv.refl _) σ z s)
  let W := wholePeriodChronologicalInteraction b v d.val
  have hE : MeasurePreserving e (EndpointVolume b) (EndpointVolume b) := by
    change MeasurePreserving (Prod.map (relabelConfiguration b σ) id ∘ Prod.swap) _ _
    exact ((measurePreserving_relabelConfiguration b σ).prod (MeasurePreserving.id _)).comp
      Measure.measurePreserving_swap
  have hA (z : LabelledEndpoints b) : MeasurePreserving a (Measure.pi (H z)) (Measure.pi (H (e z))) := by
    let S := wholePeriodHalfStep σ (Equiv.refl _) (Equiv.refl _)
    have hPin : H (e z) = H z ∘ S := by
      funext s
      simp only [H, e, Function.comp_apply, S, wholePeriodSlotEndpoints_halfReroot]
    let _ (s : Bool × Fin b.particles) : IsFiniteMeasure (H z s) :=
      wholePeriodElementaryPinnedMeasure_isFinite ⟨1, b.side⟩ d _
    rw [hPin]
    let U := MeasurableEquiv.piCongrLeft (fun _ : Bool × Fin b.particles ↦ ConfigurationPath 1 b.side) S
    have hU : MeasurePreserving U (Measure.pi fun s ↦ H z (S s)) (Measure.pi (H z)) :=
      measurePreserving_piCongrLeft (fun s ↦ H z s) S
    have hEq : (a : WholePeriodPathArray b → WholePeriodPathArray b) = U.symm := by
      funext ω s
      change a ω s = (Equiv.piCongrLeft (fun _ : Bool × Fin b.particles ↦ ConfigurationPath 1 b.side) S).symm ω s
      rw [Equiv.piCongrLeft_symm_apply]
      exact wholePeriodHalfRerootPaths_apply b σ ω s
    rw [hEq]
    exact hU.symm U
  have hL := lintegral_fixedTwoCutLoopMeasure_chronologicalPaths b v d (Equiv.refl _) σ (hf.comp R.measurable)
  have hR := lintegral_fixedTwoCutLoopMeasure_chronologicalPaths b v d (Equiv.refl _) σ hf
  change (∫⁻ p, (f ∘ R) (P p) ∂μ) = _
  refine hL.trans (_root_.Eq.trans ?_ hR.symm)
  let G (z : LabelledEndpoints b) := ∫⁻ ω, W ω * f (z, ω) ∂Measure.pi (H z)
  calc
    _ = ∫⁻ z, G (e z) ∂EndpointVolume b := by
      apply lintegral_congr
      intro z
      change (∫⁻ ω, W ω * f (e z, a ω) ∂Measure.pi (H z)) = _
      calc
        _ = ∫⁻ ω, W (a ω) * f (e z, a ω) ∂Measure.pi (H z) := by
          apply lintegral_congr
          intro ω
          change W ω * _ = wholePeriodChronologicalInteraction b v d.val
            (wholePeriodHalfRerootPaths b σ ω) * _
          rw [wholePeriodChronologicalInteraction_halfReroot]
        _ = _ := (hA z).lintegral_comp_emb a.measurableEmbedding (fun ω ↦ W ω * f (e z, ω))
    _ = _ := hE.lintegral_comp_emb e.measurableEmbedding G

end
end BoseEinstein
