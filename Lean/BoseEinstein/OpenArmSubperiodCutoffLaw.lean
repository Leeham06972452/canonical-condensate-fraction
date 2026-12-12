import BoseEinstein.OpenArmSubperiodCutoffGraph
import BoseEinstein.OpenArmSplitSubperiodPairDeficits

/-! # Almost-sure cutoff under the tested canonical lifted arms -/

namespace BoseEinstein.CanonicalSubperiodPair

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal BigOperators

noncomputable section

variable {b : Box} {Ω : Type*} [MeasurableSpace Ω]
variable (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
variable (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))

local notation "Arm" => CanonicalSubperiodLift b

theorem measurable_observedAnchor (j : RemainingArm F) : Measurable (fun ω ↦ observedAnchor D τ σ F ω j) :=
  D.measurable_anchorPosition _

theorem measurable_card_anchorNeighbors (j : RemainingArm F) :
    Measurable (fun ω ↦ (anchorNeighbors D τ σ F ω j).card) := by
  classical
  let q (ω : Ω) (i : Fin b.particles) :=
    torusDistance b.side (observedAnchor D τ σ F ω j) (D.anchorPosition ω (i, j.val.2)) ≤ 50 * D.r
  have hq (i : Fin b.particles) : MeasurableSet {ω | q ω i} := by
    let A (ω : Ω) : Torus b.side × Torus b.side := (observedAnchor D τ σ F ω j, D.anchorPosition ω (i, j.val.2))
    have hA : Measurable A :=
      (measurable_observedAnchor D τ σ F j).prodMk (D.measurable_anchorPosition (i, j.val.2))
    let d := (fun p : Torus b.side × Torus b.side ↦ torusDistance b.side p.1 p.2) ∘ A
    have hd : Measurable d := (continuous_torusDistance b.side).measurable.comp hA
    change MeasurableSet {ω | d ω ≤ 50 * D.r}
    exact measurableSet_le hd (measurable_const (a := 50 * D.r))
  let E : Finset (Fin b.particles) := Finset.univ
  change Measurable (fun ω ↦ (E.filter (q ω)).card)
  exact measurable_openArmVisitorCount E q (fun i _ ↦ hq i)

theorem measurableSet_mem_cutoffEdges (e : Edge τ σ F) : MeasurableSet {ω | e ∈ cutoffEdges D τ σ F ω} := by
  simp only [mem_cutoffEdges, Set.ofPred_and]
  exact (measurableSet_le ((continuous_torusDistance b.side).measurable.comp
    ((measurable_observedAnchor D τ σ F (left τ σ F e)).prodMk
      (measurable_observedAnchor D τ σ F (right τ σ F e)))) measurable_const).inter
    ((measurableSet_le (measurable_card_anchorNeighbors D τ σ F (left τ σ F e)) measurable_const).inter
      (measurableSet_le (measurable_card_anchorNeighbors D τ σ F (right τ σ F e)) measurable_const))

theorem fitsAnchor_taggedPinned_ae {t : ℝ} (ht : 0 < t) (ω : Ω) (j : RemainingArm F)
    (e : LabelledEndpoints ⟨1, b.side⟩) (hPin : e.1 0 = observedAnchor D τ σ F ω j) :
    ∀ᵐ a ∂openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j.val) b.side ht e,
      FitsAnchor D τ σ F ω j a := by
  let tag := subperiodCanonicalAnchorTag τ σ j.val
  have hMeas : MeasurableSet {a : Arm | FitsAnchor D τ σ F ω j a} := by
    unfold FitsAnchor
    exact (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun ((continuous_localTorusPositionProject b.side).measurable.comp measurable_snd.fst)
        measurable_const)
  rw [openArmTaggedLiftedPinnedKernel, Kernel.map_apply _ measurable_prodMk_left]
  apply (ae_map_iff (measurable_prodMk_left (x := tag)).aemeasurable hMeas).mpr
  exact (openArmLiftedPinnedKernel_pins_ae b.side ht e).mono fun a ha ↦ ⟨rfl, ha.1.trans hPin⟩

private theorem ae_of_restricted_dominance {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {s : Set X} (h : μ ≪ ν.restrict s) (hs : MeasurableSet s) {p : X → Prop}
    (hp : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂μ, p x ∧ x ∈ s := by
  have hAbs : ν.restrict s ≪ ν := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hp' : ∀ᵐ x ∂ν.restrict s, p x := hAbs.ae_le hp
  exact h.ae_le (hp'.and (ae_restrict_mem hs))

set_option maxHeartbeats 700000 in
/-- Each dominated, tested individual arm law carries the canonical pin
and satisfies its geometric survivor test. The cutoff is exact on their
product, including degenerate fibres of zero mass. -/
theorem prod_deficit_complements_eq_cutoff_ae (v : Interaction) (hRange : confinementRange v ≤ D.r)
    (ht : 0 < D.duration)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : Arm) (ω : Ω) (frozen : FrozenArm F → Arm) (pin : RemainingArm F → LabelledEndpoints ⟨1, b.side⟩)
    (hPin : ∀ j, (pin j).1 0 = observedAnchor D τ σ F ω j)
    (μ : RemainingArm F → Measure Arm) [∀ j, IsFiniteMeasure (μ j)]
    (hAC : ∀ j, μ j ≪ ((openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j.val) b.side ht (pin j)).restrict
      ((D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill (ω, frozen) j))) :
    ∀ᵐ u ∂Measure.pi μ,
      (∏ e : Edge τ σ F, ENNReal.ofReal (1 - deficit τ σ F v D.duration e (fun j ↦ u j.val))) =
        ∏ e ∈ cutoffEdges D τ σ F ω, ENNReal.ofReal (1 - deficit τ σ F v D.duration e (fun j ↦ u j.val)) := by
  let G := D.dynamicGeometry baseline
  let allowed := G.allowedArms Finset.univ F D.markPosition fill (ω, frozen)
  have hAllowed (j : RemainingArm F) : MeasurableSet (allowed j) := by
    let T : Set ((Ω × (FrozenArm F → Arm)) × Arm) :=
      {p | p.2 ∈ G.allowedArms Finset.univ F D.markPosition fill p.1 j}
    have h : MeasurableSet T :=
      G.measurableSet_recordedSectionArmAllowed Finset.univ F D.markPosition D.measurable_markPositions fill j
    let E (a : Arm) : (Ω × (FrozenArm F → Arm)) × Arm := ((ω, frozen), a)
    have hE : Measurable E := measurable_const.prodMk measurable_id
    change MeasurableSet (E ⁻¹' T)
    exact h.preimage hE
  have hInd (j : RemainingArm F) : ∀ᵐ a ∂μ j, FitsAnchor D τ σ F ω j a ∧ a ∈ allowed j := by
    have hFit := fitsAnchor_taggedPinned_ae D τ σ F ht ω j (pin j) (hPin j)
    exact ae_of_restricted_dominance (hAC j) (hAllowed j) hFit
  have hAll : ∀ᵐ u ∂Measure.pi μ, ∀ j, FitsAnchor D τ σ F ω j (u j) ∧ u j ∈ allowed j := by
    rw [ae_all_iff]
    intro j
    exact (Measure.quasiMeasurePreserving_eval μ j).ae (hInd j)
  filter_upwards [hAll] with u hu
  exact prod_deficit_complements_eq_cutoff D τ σ F v hRange baseline fill ω frozen u (fun j ↦ (hu j).1) (fun j ↦ (hu j).2)

section Canonical

variable (b) (v : Interaction) {t : ℝ} (ht : 0 < t) (radius regularity clearance : ℝ)
variable (anchorCap visitorCap : ℕ)

theorem fitsAnchor_canonicalSubperiod_ae (ω : SubperiodOuterRecord b) (j : RemainingArm F) :
    let D := canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
    ∀ᵐ a ∂canonicalSubperiodLiftKernel b ht τ σ j.val ω, FitsAnchor D τ σ F ω j a := by
  intro D
  let pin := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j.val ω
  have hPin : pin.1 0 = observedAnchor D τ σ F ω j := by
    unfold pin
    rw [subperiodOuterArmEndpoint_canonical]
    rfl
  exact fitsAnchor_taggedPinned_ae D τ σ F ht ω j pin hPin

theorem fitsAnchor_splitSubperiod_ae (root : Fin b.particles) (x y : Torus b.side)
    (ω : SubperiodSplitRecord b root) (j : RemainingArm F) :
    let D := subperiodSplitFreezeData b root x y t radius regularity clearance anchorCap visitorCap
    ∀ᵐ a ∂subperiodSplitLiftedKernel b ht root τ σ x y j.val ω, FitsAnchor D τ σ F ω j a := by
  intro D
  let pin := subperiodSplitArmPins b root τ σ x y j.val ω
  have hPin : pin.1 0 = observedAnchor D τ σ F ω j := by
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    rfl
  exact fitsAnchor_taggedPinned_ae D τ σ F ht ω j pin hPin

/-- The actual split survivor kernel sees only the cutoff graph. This
applies at every frozen record, with no positive-mass premise on a fibre. -/
theorem subperiodSplitMutualDensity_eq_cutoff_ae (hRange : confinementRange v ≤ radius)
    (root : Fin b.particles) (x y : Torus b.side)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : SubperiodSplitArm b) (z : SubperiodSplitFrozenArray b root F) :
    let D := subperiodSplitFreezeData b root x y t radius regularity clearance anchorCap visitorCap
    ∀ᵐ u ∂subperiodSplitSurvivorKernel b root v τ σ F ht x y radius regularity clearance
      anchorCap visitorCap baseline Finset.univ fill z,
      subperiodSplitMutualDensity root v t τ σ F z u =
        ∏ e ∈ cutoffEdges D τ σ F z.1, ENNReal.ofReal (1 - deficit τ σ F v t e (fun j ↦ u j.val)) := by
  intro D
  rw [subperiodSplitSurvivorKernel_apply]
  let pin (j : RemainingArm F) := subperiodSplitArmPins b root τ σ x y j.val z.1
  have hPin (j : RemainingArm F) : (pin j).1 0 = observedAnchor D τ σ F z.1 j := by
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    rfl
  let μ := subperiodSplitTestedArmMeasure b root v τ σ F ht x y radius regularity clearance
    anchorCap visitorCap baseline Finset.univ fill z
  have (j : RemainingArm F) : IsFiniteMeasure (μ j) := inferInstanceAs (IsFiniteMeasure
    (subperiodSplitTestedArmMeasure b root v τ σ F ht x y radius regularity clearance
      anchorCap visitorCap baseline Finset.univ fill z j))
  have hAC (j : RemainingArm F) : μ j ≪
      ((openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j.val) b.side ht (pin j)).restrict
        ((D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j)) :=
    withDensity_absolutelyContinuous _ _
  have h := prod_deficit_complements_eq_cutoff_ae D τ σ F v hRange ht baseline fill z.1 z.2 pin hPin μ hAC
  exact h.mono fun u hu ↦ (subperiodSplitMutualDensity_eq_pairProduct root v t τ σ F z u).trans hu

end Canonical

end
end BoseEinstein.CanonicalSubperiodPair
