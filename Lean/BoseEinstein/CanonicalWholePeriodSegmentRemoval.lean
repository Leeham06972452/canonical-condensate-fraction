import BoseEinstein.LongProbeReroot
import BoseEinstein.SingletonInteraction

/-!
# Removing marked whole-period legs from the canonical loop law

The retained branches keep their original endpoints. In particular, the
second endpoint of a retained leg can belong to a removed label. Such a
cut leaves an off-diagonal bath kernel. The arbitrary endpoint version
of the deletion inequality also covers closed rings.
-/

namespace BoseEinstein.MarkedSegment

open private measurable_freeLoopBranchWeight from BoseEinstein.ClosedCycleInsertion

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- A collection of phase-aligned segments indexed by their first vertex.
The outgoing leg of each terminal vertex is excluded from its segment. -/
structure WholePeriodCollection {ι : Type*} (σ : Equiv.Perm ι) (length : ℕ) where
  starts : Finset ι
  length_pos : 0 < length
  leg_injective : Function.Injective
    (fun p : starts × Fin length ↦ (σ ^ p.2.val) p.1.val)

namespace WholePeriodCollection

variable {ι : Type*} {σ : Equiv.Perm ι} {length : ℕ}

/-- The unordered set of outgoing leg labels to remove. -/
def removedLegs (C : WholePeriodCollection σ length) : Finset ι :=
  Finset.univ.map ⟨_, C.leg_injective⟩

theorem mem_removedLegs (C : WholePeriodCollection σ length) {x : ι} :
    x ∈ C.removedLegs ↔ ∃ s : C.starts, ∃ j : Fin length, (σ ^ j.val) s.val = x := by
  simp [removedLegs, Finset.mem_map, Prod.exists]

@[simp] theorem card_removedLegs (C : WholePeriodCollection σ length) :
    C.removedLegs.card = C.starts.card * length := by
  simp [removedLegs, Fintype.card_prod]

theorem start_mem_removedLegs (C : WholePeriodCollection σ length) (s : C.starts) :
    s.val ∈ C.removedLegs :=
  C.mem_removedLegs.mpr ⟨s, ⟨0, C.length_pos⟩, by simp⟩

/-- A ring or string can have only one selected segment ending at a
given cut vertex. There is also at most one starting there by indexing
the collection by its start set. -/
theorem terminal_injective (C : WholePeriodCollection σ length) :
    Function.Injective (fun s : C.starts ↦ (σ ^ length) s.val) :=
  (σ ^ length).injective.comp Subtype.val_injective

/-- The outgoing endpoint of a retained leg, if followed by a removed
leg, is the start of a marked segment. -/
theorem exists_start_of_retained_removed (C : WholePeriodCollection σ length) {x : ι}
    (hx : x ∉ C.removedLegs) (hy : σ x ∈ C.removedLegs) :
    ∃ s : C.starts, s.val = σ x := by
  obtain ⟨s, j, hj⟩ := C.mem_removedLegs.mp hy
  obtain h | h := Nat.eq_zero_or_pos j.val
  · exact ⟨s, by simpa [h] using hj⟩
  · exfalso
    apply hx
    refine C.mem_removedLegs.mpr ⟨s, ⟨j.val - 1, by have := j.isLt; omega⟩, σ.injective ?_⟩
    simpa only [← Equiv.Perm.mul_apply, ← pow_succ', show j.val - 1 + 1 = j.val by omega] using hj

/-- If a removed leg runs into a retained one, the shared endpoint is
the terminal cut vertex of the corresponding marked segment. -/
theorem exists_terminal_of_removed_retained (C : WholePeriodCollection σ length) {x : ι}
    (hx : x ∈ C.removedLegs) (hy : σ x ∉ C.removedLegs) :
    ∃ s : C.starts, (σ ^ length) s.val = σ x := by
  obtain ⟨s, j, hj⟩ := C.mem_removedLegs.mp hx
  have hsucc : (σ ^ (j.val + 1)) s.val = σ x := by
    simpa only [pow_succ', Equiv.Perm.mul_apply] using congrArg σ hj
  have hlt : ¬j.val + 1 < length := fun h ↦ hy (C.mem_removedLegs.mpr ⟨s, ⟨j.val + 1, h⟩, hsucc⟩)
  have hlen : j.val + 1 = length := by have := j.isLt; omega
  exact ⟨s, (congrArg (fun n : ℕ ↦ (σ ^ n) s.val) hlen).symm.trans hsucc⟩

/-- Each removed label occurs exactly once as a segment leg. -/
def removedLegEquiv (C : WholePeriodCollection σ length) :
    (C.starts × Fin length) ≃ C.removedLegs :=
  Equiv.ofBijective (fun p ↦ ⟨(σ ^ p.2.val) p.1.val, C.mem_removedLegs.mpr ⟨p.1, p.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ C.leg_injective (congrArg Subtype.val h), by
      intro x
      obtain ⟨s, j, hj⟩ := C.mem_removedLegs.mp x.property
      exact ⟨(s, j), Subtype.ext hj⟩⟩

private def removedLegLabelling (C : WholePeriodCollection σ length) :
    Fin (C.starts.card * length) ≃ C.removedLegs :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Put the bath first and the removed legs second, preserving the
original labels on both sets. -/
def labelSplit {N : ℕ} {σ : Equiv.Perm (Fin N)} (C : WholePeriodCollection σ length) :
    Fin (N - C.starts.card * length) ⊕ Fin (C.starts.card * length) ≃ Fin N := by
  classical
  let D := (C.removedLegs : Set (Fin N))
  have hcard : Fintype.card (Dᶜ : Set (Fin N)) = N - C.starts.card * length := by
    have h := Fintype.card_congr (Equiv.Set.sumCompl D)
    rw [Fintype.card_sum, Fintype.card_fin,
      show Fintype.card D = C.starts.card * length by simp [D]] at h
    omega
  exact ((Fintype.equivFinOfCardEq hcard).symm.sumCongr C.removedLegLabelling).trans
    ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl D))

/-- The coordinate of this marked segment leg in the removed sector. -/
def legIndex (C : WholePeriodCollection σ length) (s : C.starts) (j : Fin length) :
    Fin (C.starts.card * length) :=
  C.removedLegLabelling.symm (C.removedLegEquiv (s, j))

@[simp] theorem labelSplit_legIndex {N : ℕ} {σ : Equiv.Perm (Fin N)}
    (C : WholePeriodCollection σ length) (s : C.starts) (j : Fin length) :
    C.labelSplit (.inr (C.legIndex s j)) = (σ ^ j.val) s.val := by
  change (C.removedLegLabelling (C.removedLegLabelling.symm (C.removedLegEquiv (s, j)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

end WholePeriodCollection

private theorem loopBranchWeight_le_removeWholeLegs (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {a d : ℕ} (e : Fin a ⊕ Fin d ≃ Fin b.particles)
    (p : LabelledEndpoints b) (r : LoopBranch b) :
    loopBranchWeight b v t p r ≤
      loopBranchWeight (b.withParticles a) v t (splitLoopEndpoints b e p).1 (splitLoopBranch b e r).1 *
        freeLoopBranchWeight (b.withParticles d) t (splitLoopEndpoints b e p).2
          (splitLoopBranch b e r).2 := by
  let A := b.withParticles a
  let D := b.withParticles d
  let E := splitLoopEndpoints b e
  let R := splitLoopBranch b e
  have hPath := interactionPathWeight_le_restrict b v ht (bathLabelEmbedding e) (loopBranchPath b t p r)
  have hR : restrictConfigurationPath b (bathLabelEmbedding e) (loopBranchPath b t p r) =
      loopBranchPath A t (E p).1 (R r).1 := by
    dsimp only [E, R]
    rw [splitLoopEndpoints_fst, splitLoopBranch_fst]
    exact loopBranchPath_restrict b t (bathLabelEmbedding e) p r
  rw [hR] at hPath
  have hPDF : displacementPDF b t (windingDisplacement b p r.1) =
      displacementPDF A t (windingDisplacement A (E p).1 (R r).1.1) *
        displacementPDF D t (windingDisplacement D (E p).2 (R r).2.1) := by
    change displacementPDF b t (windingDisplacement b p r.1) =
      displacementPDF A t (windingDisplacement A (E p).1 (splitPi (directionPartition e) r.1).1) *
        displacementPDF D t (windingDisplacement D (E p).2 (splitPi (directionPartition e) r.1).2)
    simpa only [A, D, E, splitLoopEndpoints_fst, splitLoopEndpoints_snd] using
      displacementPDF_split b e t p r.1
  rw [loopBranchWeight, hPDF]
  refine (mul_le_mul' le_rfl hPath).trans_eq ?_
  unfold loopBranchWeight freeLoopBranchWeight
  ac_rfl

/-- Keep the two winding and path-noise records for each removed leg. -/
def wholePeriodRemovedBranchRecords (b : Box) {a d : ℕ} (e : Fin a ⊕ Fin d ≃ Fin b.particles)
    (r : LoopBranch b × LoopBranch b) : LoopBranch (b.withParticles d) × LoopBranch (b.withParticles d) :=
  ((splitLoopBranch b e r.1).2, (splitLoopBranch b e r.2).2)

/-- Read the actual two pinned paths on each removed leg, each oriented
outward from the midpoint in the canonical loop coordinates. -/
def wholePeriodRemovedHalfPaths (b : Box) (t : ℝ) {a d : ℕ} (e : Fin a ⊕ Fin d ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (P : LabelledEndpoints b)
    (r : LoopBranch (b.withParticles d) × LoopBranch (b.withParticles d)) :
    ConfigurationPath d b.side × ConfigurationPath d b.side :=
  let E := splitLoopEndpoints b e
  (loopBranchPath (b.withParticles d) t (E P).2 r.1,
    loopBranchPath (b.withParticles d) t (E (P.1, relabelConfiguration b σ P.2)).2 r.2)

set_option maxHeartbeats 1600000 in
theorem measurable_wholePeriodRemovedHalfPaths (b : Box) (t : ℝ) {a d : ℕ}
    (e : Fin a ⊕ Fin d ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) :
    Measurable (Function.uncurry (wholePeriodRemovedHalfPaths b t e σ)) := by
  let D := b.withParticles d
  let P := LabelledEndpoints b × (LoopBranch D × LoopBranch D)
  let E := splitLoopEndpoints b e
  let Q (p : P) : LabelledEndpoints b := (p.1.1, relabelConfiguration b σ p.1.2)
  let W (p : LabelledEndpoints D × LoopBranch D) := loopBranchPath D t p.1 p.2
  have hW : Measurable W := measurable_loopBranchPath D t
  have hQ : Measurable Q := measurable_fst.fst.prodMk
    ((relabelConfiguration b σ).measurable.comp measurable_fst.snd)
  have h₁ : Measurable (fun p : P ↦ ((E p.1).2, p.2.1)) :=
    (E.measurable.snd.comp measurable_fst).prodMk measurable_snd.fst
  have h₂ : Measurable (fun p : P ↦ ((E (Q p)).2, p.2.2)) :=
    (E.measurable.snd.comp hQ).prodMk measurable_snd.snd
  change Measurable (fun p : P ↦ (W ((E p.1).2, p.2.1), W ((E (Q p)).2, p.2.2)))
  exact (hW.comp h₁).prodMk (hW.comp h₂)

private theorem wholePeriodRemovedHalfPaths_eq_restrict (b : Box) (t : ℝ) {a d : ℕ}
    (e : Fin a ⊕ Fin d ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) :
    let J (i : Fin d) := e (.inr i)
    wholePeriodRemovedHalfPaths b t e σ p.1 (wholePeriodRemovedBranchRecords b e p.2) =
      (restrictConfigurationPath b J (loopBranchPath b t p.1 p.2.1),
        restrictConfigurationPath b J (loopBranchPath b t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2)) := by
  dsimp only [wholePeriodRemovedHalfPaths, wholePeriodRemovedBranchRecords]
  simp only [splitLoopEndpoints_snd, splitLoopBranch_snd, loopBranchPath_restrict]

/-- The removed records recover both original half paths for each leg
of each admissible marked segment. -/
theorem wholePeriodRemovedHalfPaths_leg (b : Box) (t : ℝ) {length : ℕ}
    {σ : Equiv.Perm (Fin b.particles)} (C : WholePeriodCollection σ length)
    (p : LoopPathSample b) (s : C.starts) (j : Fin length) (u : Time) :
    let q := wholePeriodRemovedHalfPaths b t C.labelSplit σ p.1
      (wholePeriodRemovedBranchRecords b C.labelSplit p.2)
    (q.1 u (C.legIndex s j), q.2 u (C.legIndex s j)) =
      (loopBranchPath b t p.1 p.2.1 u ((σ ^ j.val) s.val),
        loopBranchPath b t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2 u ((σ ^ j.val) s.val)) := by
  rw [wholePeriodRemovedHalfPaths_eq_restrict]
  simp [restrictConfiguration]

/-- At the two retained endpoint pairs, integrate the interacting bath
bridges and the freely weighted removed bridges independently. The test
may depend jointly on all removed bridges and all physical cut positions.
The closing permutation may carry retained labels into the removed set. -/
theorem lintegral_fixedPermutationLoopMeasure_removeWholeLegs (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {a d : ℕ} (e : Fin a ⊕ Fin d ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles))
    {F : LabelledEndpoints b → LoopBranch (b.withParticles d) × LoopBranch (b.withParticles d) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ p, F p.1 (wholePeriodRemovedBranchRecords b e p.2) ∂fixedPermutationLoopMeasure b v t σ) ≤
      ∫⁻ P, let Q := (P.1, relabelConfiguration b σ P.2)
        let E := splitLoopEndpoints b e
        (bridgeEndpointKernel (b.withParticles a) t (interactionPathWeight (b.withParticles a) v t) (E P).1 *
          bridgeEndpointKernel (b.withParticles a) t (interactionPathWeight (b.withParticles a) v t) (E Q).1) *
          ∫⁻ r, (freeLoopBranchWeight (b.withParticles d) t (E P).2 r.1 *
            freeLoopBranchWeight (b.withParticles d) t (E Q).2 r.2) * F P r
            ∂(loopBranchReference (b.withParticles d)).prod (loopBranchReference (b.withParticles d))
        ∂EndpointVolume b := by
  let A := b.withParticles a
  let D := b.withParticles d
  let E := splitLoopEndpoints b e
  let R := splitLoopBranch b e
  let R₂ := (R.prodCongr R).trans interleaveProducts
  let ν := (loopBranchReference b).prod (loopBranchReference b)
  let νA := (loopBranchReference A).prod (loopBranchReference A)
  let νD := (loopBranchReference D).prod (loopBranchReference D)
  let G (p : LoopPathSample b) := F p.1 (wholePeriodRemovedBranchRecords b e p.2)
  have hRecords : Measurable (wholePeriodRemovedBranchRecords b e) :=
    (R.measurable.snd.comp measurable_fst).prodMk (R.measurable.snd.comp measurable_snd)
  have hG : Measurable G := hF.comp (measurable_fst.prodMk (hRecords.comp measurable_snd))
  have hW : Measurable (loopSampleWeight b v t σ) := measurable_loopSampleWeight b v t σ
  rw [fixedPermutationLoopMeasure, lintegral_withDensity_eq_lintegral_mul _ hW hG]
  let H (p : LoopPathSample b) := loopSampleWeight b v t σ p * G p
  have hH : Measurable H := hW.mul hG
  change (∫⁻ p, H p ∂(EndpointVolume b).prod ν) ≤ _
  rw [lintegral_prod H hH.aemeasurable]
  apply lintegral_mono
  intro P
  let Q := (P.1, relabelConfiguration b σ P.2)
  let Bath (r : LoopBranch A × LoopBranch A) :=
    loopBranchWeight A v t (E P).1 r.1 * loopBranchWeight A v t (E Q).1 r.2
  let Removed (r : LoopBranch D × LoopBranch D) :=
    (freeLoopBranchWeight D t (E P).2 r.1 * freeLoopBranchWeight D t (E Q).2 r.2) * F P r
  have hBath : Measurable Bath :=
    ((measurable_loopBranchWeight_at A v t _).comp measurable_fst).mul
      ((measurable_loopBranchWeight_at A v t _).comp measurable_snd)
  have hRemoved : Measurable Removed :=
    (((measurable_freeLoopBranchWeight_fixed D t _).comp measurable_fst).mul
      ((measurable_freeLoopBranchWeight_fixed D t _).comp measurable_snd)).mul
      (hF.comp (measurable_const.prodMk measurable_id))
  have hSplit := measurePreserving_splitLoopBranch b e
  have hR₂ : MeasurePreserving R₂ ν (νA.prod νD) :=
    (measurePreserving_interleaveProducts (loopBranchReference A) (loopBranchReference D)
      (loopBranchReference A) (loopBranchReference D)).comp (hSplit.prod hSplit)
  calc
    _ ≤ ∫⁻ r, Bath (R₂ r).1 * Removed (R₂ r).2 ∂ν := by
      apply lintegral_mono
      intro r
      change (loopBranchWeight b v t P r.1 * loopBranchWeight b v t Q r.2) * G (P, r) ≤ _
      refine (mul_le_mul' (mul_le_mul' (loopBranchWeight_le_removeWholeLegs b v ht e P r.1)
        (loopBranchWeight_le_removeWholeLegs b v ht e Q r.2)) le_rfl).trans_eq ?_
      dsimp only [Bath, Removed, R₂, R, E, MeasurableEquiv.trans_apply, interleaveProducts, G,
        wholePeriodRemovedBranchRecords]
      ac_rfl
    _ = (∫⁻ r, Bath r ∂νA) * ∫⁻ r, Removed r ∂νD := by
      let f (r : (LoopBranch A × LoopBranch A) × (LoopBranch D × LoopBranch D)) := Bath r.1 * Removed r.2
      calc
        _ = ∫⁻ r, f r ∂νA.prod νD := hR₂.lintegral_comp_emb R₂.measurableEmbedding f
        _ = _ := lintegral_prod_mul hBath.aemeasurable hRemoved.aemeasurable
    _ = _ := by
      rw [show (∫⁻ r, Bath r ∂νA) = _ from
        lintegral_prod_mul (measurable_loopBranchWeight_at A v t (E P).1).aemeasurable
          (measurable_loopBranchWeight_at A v t (E Q).1).aemeasurable,
        lintegral_loopBranchWeight, lintegral_loopBranchWeight]

/-- The physical interaction deletion bound for an admissible collection.
The path test may use both half paths of every selected leg together
with the actual cut positions. -/
theorem lintegral_fixedPermutationLoopMeasure_removeWholePeriodCollection (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {length : ℕ} {σ : Equiv.Perm (Fin b.particles)}
    (C : WholePeriodCollection σ length)
    {F : LabelledEndpoints b → (ConfigurationPath (C.starts.card * length) b.side ×
      ConfigurationPath (C.starts.card * length) b.side) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    let a := b.particles - C.starts.card * length
    let d := C.starts.card * length
    let e := C.labelSplit
    let J (i : Fin d) := e (.inr i)
    (∫⁻ p, F p.1 (restrictConfigurationPath b J (loopBranchPath b t p.1 p.2.1),
      restrictConfigurationPath b J (loopBranchPath b t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2))
      ∂fixedPermutationLoopMeasure b v t σ) ≤
      ∫⁻ P, let Q := (P.1, relabelConfiguration b σ P.2)
        let E := splitLoopEndpoints b e
        (bridgeEndpointKernel (b.withParticles a) t (interactionPathWeight (b.withParticles a) v t) (E P).1 *
          bridgeEndpointKernel (b.withParticles a) t (interactionPathWeight (b.withParticles a) v t) (E Q).1) *
          ∫⁻ r, (freeLoopBranchWeight (b.withParticles d) t (E P).2 r.1 *
            freeLoopBranchWeight (b.withParticles d) t (E Q).2 r.2) *
              F P (wholePeriodRemovedHalfPaths b t e σ P r)
            ∂(loopBranchReference (b.withParticles d)).prod (loopBranchReference (b.withParticles d))
        ∂EndpointVolume b := by
  dsimp only
  let G P r := F P (wholePeriodRemovedHalfPaths b t C.labelSplit σ P r)
  have hG : Measurable (Function.uncurry G) :=
    hF.comp (measurable_fst.prodMk (measurable_wholePeriodRemovedHalfPaths b t C.labelSplit σ))
  simpa only [G, wholePeriodRemovedHalfPaths_eq_restrict] using
    lintegral_fixedPermutationLoopMeasure_removeWholeLegs b v ht C.labelSplit σ hG

/-- The off-diagonal bath kernel after integrating its common midpoint.
This representative is defined also when some of the two endpoint arrays
coincide, as they do outside the string insertion cuts. -/
def wholePeriodBathEndpointKernel (b : Box) (v : Interaction) (t : ℝ)
    (x y : Configuration b) : ℝ≥0∞ :=
  let K := bridgeEndpointKernel b t (interactionPathWeight b v t)
  ∫⁻ z, K (z, x) * K (z, y)

set_option maxHeartbeats 800000 in
/-- Separating the retained and removed midpoint coordinates leaves the
exact bath endpoint kernel, integrated against the weight on the removed
midpoints and the original phase-cut positions. -/
theorem lintegral_wholePeriodBath_midpoint (b : Box) (v : Interaction) (t : ℝ)
    {a d : ℕ} (e : Fin a ⊕ Fin d ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    {G : Configuration b × Configuration (b.withParticles d) → ℝ≥0∞} (hG : Measurable G) :
    let E := splitCycleConfiguration b e
    let K := bridgeEndpointKernel (b.withParticles a) t (interactionPathWeight (b.withParticles a) v t)
    (∫⁻ p, K ((E p.1).1, (E p.2).1) * K ((E p.1).1, (E (relabelConfiguration b σ p.2)).1) *
      G (p.2, (E p.1).2) ∂EndpointVolume b) =
      ∫⁻ y : Configuration b, wholePeriodBathEndpointKernel (b.withParticles a) v t
        (E y).1 (E (relabelConfiguration b σ y)).1 * ∫⁻ z, G (y, z) := by
  intro E K
  let A := b.withParticles a
  let D := b.withParticles d
  let Y (p : LabelledEndpoints b) := relabelConfiguration b σ p.2
  have hY : Measurable Y := (relabelConfiguration b σ).measurable.comp measurable_snd
  have hK : Measurable K :=
    measurable_bridgeEndpointKernel A t (measurable_interactionPathWeight A v t)
  let F (p : LabelledEndpoints b) :=
    K ((E p.1).1, (E p.2).1) * K ((E p.1).1, (E (Y p)).1) * G (p.2, (E p.1).2)
  have hMid : Measurable (fun p : LabelledEndpoints b ↦ (E p.1).1) :=
    E.measurable.fst.comp measurable_fst
  have hF : Measurable F := (((hK.comp (hMid.prodMk (E.measurable.fst.comp measurable_snd))).mul
    (hK.comp (hMid.prodMk (E.measurable.fst.comp hY))))).mul
      (hG.comp (measurable_snd.prodMk (E.measurable.snd.comp measurable_fst)))
  change (∫⁻ p, F p ∂EndpointVolume b) = _
  rw [lintegral_prod_symm' F hF]
  apply lintegral_congr
  intro y
  let x := (E y).1
  let x' := (E (relabelConfiguration b σ y)).1
  let k (z : Configuration A) := K (z, x) * K (z, x')
  let g (w : Configuration D) := G (y, w)
  let H (z : Configuration A × Configuration D) := k z.1 * g z.2
  have hE := measurePreserving_splitCycleConfiguration b e
  have hk : Measurable k := (hK.comp (measurable_id.prodMk measurable_const)).mul
    (hK.comp (measurable_id.prodMk measurable_const))
  have hg : Measurable g := hG.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ z, H (E z)) = (∫⁻ z, k z) * ∫⁻ w, g w
  calc
    _ = ∫⁻ z, H z ∂(volume : Measure (Configuration A)).prod (volume : Measure (Configuration D)) :=
      hE.lintegral_comp_emb E.measurableEmbedding H
    _ = _ := lintegral_prod_mul hk.aemeasurable hg.aemeasurable

/-- Integrate any test of the two deleted half paths with the free
winding and noise laws, at the given physical end and midpoint positions. -/
def wholePeriodRemovedEndpointWeight (b : Box) (t : ℝ)
    (x y z : Configuration b)
    (F : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ r : LoopBranch b × LoopBranch b,
    (freeLoopBranchWeight b t (z, x) r.1 * freeLoopBranchWeight b t (z, y) r.2) *
      F (loopBranchPath b t (z, x) r.1, loopBranchPath b t (z, y) r.2)
    ∂(loopBranchReference b).prod (loopBranchReference b)

set_option maxHeartbeats 1600000 in
/-- After removing the marked legs and integrating the bath midpoint,
the bath contributes its open endpoint kernel. All deleted legs appear
only in the free bridge integral, with shared phase-cut vertices. -/
theorem lintegral_fixedPermutationLoopMeasure_removeWholePeriodCollection_endpoint (b : Box)
    (v : Interaction) {t : ℝ} (ht : 0 ≤ t) {length : ℕ} {σ : Equiv.Perm (Fin b.particles)}
    (C : WholePeriodCollection σ length)
    {F : ConfigurationPath (C.starts.card * length) b.side ×
      ConfigurationPath (C.starts.card * length) b.side → ℝ≥0∞} (hF : Measurable F) :
    let a := b.particles - C.starts.card * length
    let d := C.starts.card * length
    let J (i : Fin d) := C.labelSplit (.inr i)
    let E := splitCycleConfiguration b C.labelSplit
    (∫⁻ p, F (restrictConfigurationPath b J (loopBranchPath b t p.1 p.2.1),
      restrictConfigurationPath b J (loopBranchPath b t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2))
      ∂fixedPermutationLoopMeasure b v t σ) ≤
      ∫⁻ y : Configuration b, let y' := E (relabelConfiguration b σ y)
        wholePeriodBathEndpointKernel (b.withParticles a) v t (E y).1 y'.1 *
          ∫⁻ z, wholePeriodRemovedEndpointWeight (b.withParticles d) t (E y).2 y'.2 z F := by
  intro a d J E
  let D := b.withParticles d
  let G (p : Configuration b × Configuration D) := wholePeriodRemovedEndpointWeight D t
    (E p.1).2 (E (relabelConfiguration b σ p.1)).2 p.2 F
  have hG : Measurable G := by
    let P := (Configuration b × Configuration D) × (LoopBranch D × LoopBranch D)
    let W (p : LabelledEndpoints D × LoopBranch D) := freeLoopBranchWeight D t p.1 p.2
    let U (p : LabelledEndpoints D × LoopBranch D) := loopBranchPath D t p.1 p.2
    let Q₁ (p : P) : LabelledEndpoints D × LoopBranch D := ((p.1.2, (E p.1.1).2), p.2.1)
    let Q₂ (p : P) : LabelledEndpoints D × LoopBranch D :=
      ((p.1.2, (E (relabelConfiguration b σ p.1.1)).2), p.2.2)
    have hW : Measurable W := measurable_freeLoopBranchWeight D t
    have hU : Measurable U := measurable_loopBranchPath D t
    have hQ₁ : Measurable Q₁ := (measurable_fst.snd.prodMk
      (E.measurable.snd.comp measurable_fst.fst)).prodMk measurable_snd.fst
    have hQ₂ : Measurable Q₂ := (measurable_fst.snd.prodMk
      (E.measurable.snd.comp ((relabelConfiguration b σ).measurable.comp measurable_fst.fst))).prodMk
        measurable_snd.snd
    let f (p : P) := (W (Q₁ p) * W (Q₂ p)) * F (U (Q₁ p), U (Q₂ p))
    have hf : Measurable f := ((hW.comp hQ₁).mul (hW.comp hQ₂)).mul
      (hF.comp ((hU.comp hQ₁).prodMk (hU.comp hQ₂)))
    exact hf.lintegral_prod_right'
  let F' (_ : LabelledEndpoints b) := F
  have hF' : Measurable (Function.uncurry F') := hF.comp measurable_snd
  refine (lintegral_fixedPermutationLoopMeasure_removeWholePeriodCollection b v ht C hF').trans_eq ?_
  exact lintegral_wholePeriodBath_midpoint b v t C.labelSplit σ hG

end
end BoseEinstein.MarkedSegment
