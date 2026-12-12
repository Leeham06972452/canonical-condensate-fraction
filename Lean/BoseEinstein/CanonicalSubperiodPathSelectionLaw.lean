import BoseEinstein.DeletionTransportTerminalSelectionCouplingAE
import BoseEinstein.CanonicalSubperiodClosedEnvironment
import BoseEinstein.OpenArmCanonicalSubperiodClosedObservedNormalization

/-! # A normalized coupling of full paths and the closed positive selection -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box)

abbrev CanonicalSubperiodFrozenStratum :=
  (Equiv.Perm (Fin b.particles) × Equiv.Perm (Fin b.particles)) ×
    Finset.powerset (Finset.univ : Finset (Fin b.particles))

abbrev CanonicalSubperiodPathSelectionFibre (j : CanonicalSubperiodFrozenStratum b) :=
  CanonicalSubperiodArmArray b × (RemainingArm j.2.val → Bool)

instance (j : CanonicalSubperiodFrozenStratum b) : MeasurableSpace (CanonicalSubperiodPathSelectionFibre b j) :=
  inferInstanceAs (MeasurableSpace (CanonicalSubperiodArmArray b × (RemainingArm j.2.val → Bool)))

/-- Retain the actual complete trajectory alongside its positive selection
and the original two assignments. -/
abbrev CanonicalSubperiodPathSelectionSample :=
  Σ j : CanonicalSubperiodFrozenStratum b, CanonicalSubperiodPathSelectionFibre b j

def canonicalSubperiodPathSelectionPath (p : CanonicalSubperiodPathSelectionSample b) :
    CanonicalSubperiodArmArray b := p.2.1

theorem measurable_canonicalSubperiodPathSelectionPath :
    Measurable (canonicalSubperiodPathSelectionPath b) :=
  measurable_deletionSigmaFamily fun _ ↦ measurable_fst

local notation "Selected" => (Σ j : CanonicalSubperiodSelectedStratum b, CanonicalSubperiodSelectedFibre b j)
local notation "Paths" => CanonicalSubperiodPathSelectionSample b
local notation "J" => CanonicalSubperiodFrozenStratum b
local notation "Lift" => CanonicalSubperiodArmArray b

private def frozenEndpointRead (F : Finset (Fin b.particles)) :
    Lift → SubperiodFrozenMarkExterior b F × UnfrozenMarkPositions b F :=
  splitCanonicalSubperiodFrozenMarks b F ∘ Prod.fst ∘ exposeFrozenArmArray F

private theorem measurable_frozenEndpointRead (F : Finset (Fin b.particles)) :
    Measurable (frozenEndpointRead b F) :=
  (splitCanonicalSubperiodFrozenMarks b F).measurable.comp
    (measurable_fst.comp (exposeFrozenArmArray F).measurable)

private def selectedTag (j : J) (p :
    SubperiodFrozenMarkExterior b j.2.val × ((RemainingArm j.2.val → Bool) × UnfrozenMarkPositions b j.2.val)) :
    Selected :=
  ⟨(j.1, ⟨j.2, p.2.1⟩), (p.1, p.2.2)⟩

private theorem measurable_selectedTag (j : J) : Measurable (selectedTag b j) := by
  let sel := (RemainingArm j.2.val → Bool)
  let z := SubperiodFrozenMarkExterior b j.2.val
  let u := UnfrozenMarkPositions b j.2.val
  let f (p : sel × (z × u)) : Selected :=
    ⟨(j.1, ⟨j.2, p.1⟩), p.2⟩
  have hf : Measurable f := measurable_from_prod_countable_right fun s ↦
    (measurableEmbedding_deletionSigmaMk (E := CanonicalSubperiodSelectedFibre b)
      (j.1, ⟨j.2, s⟩)).measurable
  exact hf.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

/-- The actual exterior and all surviving positions are read with the
original assignments and positive selection attached. -/
def canonicalSubperiodPathSelectionSelected (p : Paths) : Selected :=
  let e := frozenEndpointRead b p.1.2.val p.2.1
  selectedTag b p.1 (e.1, p.2.2, e.2)

theorem measurable_canonicalSubperiodPathSelectionSelected :
    Measurable (canonicalSubperiodPathSelectionSelected b) := by
  apply measurable_deletionSigmaFamily
  intro j
  let h := (measurable_frozenEndpointRead b j.2.val).comp
    (measurable_fst : Measurable (Prod.fst : CanonicalSubperiodPathSelectionFibre b j → Lift))
  exact (measurable_selectedTag b j).comp (h.fst.prodMk (measurable_snd.prodMk h.snd))

/-- Both subperiod arms of the marked label are available precisely when
the label is unfrozen and neither arm is recorded. This event records a
selection loss only for an unfrozen label. -/
def canonicalSubperiodPathSelectionLost (i : Fin b.particles) (p : Paths) : Prop :=
  ∃ h : i ∉ p.1.2.val, p.2.2 ⟨(i, 0), h⟩ = true ∨ p.2.2 ⟨(i, 1), h⟩ = true

theorem measurableSet_canonicalSubperiodPathSelectionLost (i : Fin b.particles) :
    MeasurableSet {p : Paths | canonicalSubperiodPathSelectionLost b i p} := by
  change MeasurableSet[⨅ j, (inferInstance : MeasurableSpace (CanonicalSubperiodPathSelectionFibre b j)).map
    (Sigma.mk j)] _
  rw [MeasurableSpace.measurableSet_iInf]
  intro j
  by_cases hi : i ∉ j.2.val
  · change MeasurableSet {a : CanonicalSubperiodPathSelectionFibre b j |
      ∃ h : i ∉ j.2.val, a.2 ⟨(i, 0), h⟩ = true ∨ a.2 ⟨(i, 1), h⟩ = true}
    have hTest (d : Fin 2) : Measurable (fun a : CanonicalSubperiodPathSelectionFibre b j ↦
        a.2 ⟨(i, d), hi⟩) := (measurable_pi_apply _).comp measurable_snd
    have he : {a : CanonicalSubperiodPathSelectionFibre b j |
      ∃ h : i ∉ j.2.val, a.2 ⟨(i, 0), h⟩ = true ∨ a.2 ⟨(i, 1), h⟩ = true} =
        {a | a.2 ⟨(i, 0), hi⟩ = true} ∪ {a | a.2 ⟨(i, 1), hi⟩ = true} := by
      ext a
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hi, h⟩⟩
    rw [he]
    exact (measurableSet_eq_fun (hTest 0) measurable_const).union
      (measurableSet_eq_fun (hTest 1) measurable_const)
  · change MeasurableSet {a : CanonicalSubperiodPathSelectionFibre b j |
      ∃ h : i ∉ j.2.val, a.2 ⟨(i, 0), h⟩ = true ∨ a.2 ⟨(i, 1), h⟩ = true}
    simp [hi]

variable (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

/-- The complete selected closed law before erasing the original names. -/
def canonicalSubperiodSelectedLaw (q : ℝ) : Measure Selected :=
  deletionSigmaEnvironment (fun _ ↦ canonicalSubperiodLiftedNormalization b v T)
    (canonicalSubperiodSelectedFibreMeasure b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill q)

local notation "ν[" q "]" => canonicalSubperiodSelectedLaw b v T l hr radius regularity clearance
  anchorCap visitorCap baseline fill q
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "N" => canonicalSubperiodLiftedNormalization b v T
local notation "lift" => canonicalSubperiodLiftedMeasure b v T l hr
local notation "terminal" F => Set.ofPred (fun p ↦ OpenArmDynamicFreezeGeometry.terminalSet
  (OpenArmSubperiodFreezeData.dynamicGeometry D baseline) Finset.univ (OpenArmSubperiodFreezeData.markPosition D) p = F)

include fill in
private theorem sum_restrict_terminal_eq (τ σ : Equiv.Perm (Fin b.particles)) :
    (∑ F : Finset.powerset (Finset.univ : Finset (Fin b.particles)),
      (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ).restrict (terminal F.val)) =
        canonicalSubperiodLiftedBranchMeasure b v l hr τ σ := by
  let G := (D).dynamicGeometry baseline
  let E (F : Finset.powerset (Finset.univ : Finset (Fin b.particles))) : Set Lift := terminal F.val
  have hE (F : Finset.powerset (Finset.univ : Finset (Fin b.particles))) : MeasurableSet (E F) :=
    G.measurableSet_terminalSet_eq (Finset.mem_powerset.mp F.property) (D).markPosition
      (D).measurable_markPositions fill
  have hDisjoint : Pairwise (fun F F' ↦ Disjoint (E F) (E F')) := by
    intro F F' hne
    exact disjoint_left.mpr fun _ hp hq ↦ hne (Subtype.ext (hp.symm.trans hq))
  have hCover : (⋃ F, E F) = univ := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⟨G.terminalSet Finset.univ (D).markPosition p,
      Finset.mem_powerset.mpr (G.terminalSet_subset _ _ _)⟩, rfl⟩
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hDisjoint hE, hCover, Measure.restrict_univ]

set_option maxHeartbeats 1900000 in
/-- The almost-sure diagonal split bound supplies a probability coupling
of the complete canonical paths and the exact closed selected law.
The marginal on paths after losing either arm of any unfrozen label is
dominated by six times q times the original canonical lifted measure. -/
theorem exists_canonicalSubperiodPathSelectionLaw_supported
    (hl : 0 < l) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (hRadius : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hSplit : ∀ (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
      (root : Fin b.particles) (hRoot : root ∉ F) (x : Torus b.side),
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε x x) :
    ∃ P : Measure Paths, IsProbabilityMeasure P ∧
      MeasurePreserving (canonicalSubperiodPathSelectionPath b) P lift ∧
      MeasurePreserving (canonicalSubperiodPathSelectionSelected b) P ν[q] ∧
      (∀ i : Fin b.particles,
        (P.restrict {p | canonicalSubperiodPathSelectionLost b i p}).map
          (canonicalSubperiodPathSelectionPath b) ≤ ENNReal.ofReal (6 * q) • lift) ∧
      (∀ H : J → Lift → Prop, (∀ j, ∀ᵐ p ∂(canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2).restrict
        (terminal j.2.val), H j p) → ∀ᵐ p ∂P, H p.1 p.2.1) := by
  let W (j : J) := (canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2).restrict
    (terminal j.2.val)
  let A (j : J) := OpenArmEndpointModel.augmentedExteriorMeasure
    (canonicalSubperiodCutoffEndpointModel b v hr j.1.1 j.1.2 j.2.val radius regularity clearance
      anchorCap visitorCap baseline fill)
    ((canonicalSubperiodFrozenMarkPrior b l hr j.1.1 j.1.2 j.2.val).prod volume) q
    (canonicalSubperiodPhysicalEndpointBase b v l hr j.1.1 j.1.2 Finset.univ j.2.val radius
      regularity clearance anchorCap visitorCap baseline fill)
  have hCouple (j : J) : ∃ P : Measure (CanonicalSubperiodPathSelectionFibre b j),
      MeasurePreserving Prod.fst P (W j) ∧
      MeasurePreserving (fun p ↦ ((frozenEndpointRead b j.2.val p.1).1, p.2,
        (frozenEndpointRead b j.2.val p.1).2)) P (A j) ∧
      ∀ i : {i : Fin b.particles // i ∉ j.2.val},
        (P.restrict {p | p.2 ⟨(i.val, 0), i.property⟩ = true ∨
          p.2 ⟨(i.val, 1), i.property⟩ = true}).map Prod.fst ≤ ENNReal.ofReal (6 * q) • W j :=
    exists_canonicalSubperiodPathSelectionCoupling_localLoss_ae b v hr j.1.1 j.1.2 j.2.val radius regularity
      clearance anchorCap visitorCap baseline fill hl hRadius hRange hε hq hq₁ hScale hqSmall
      (canonicalSubperiodClosedDeficitAt_ae_of_split b v l hr j.1.1 j.1.2 j.2.val radius regularity clearance
        anchorCap visitorCap baseline fill hl ε (hSplit j.1.1 j.1.2 j.2.val))
  choose P hPath hSelection hLoss using hCouple
  let μ := deletionSigmaEnvironment (fun _ ↦ N) P
  have hSumW : (∑ j, N • W j) = lift := by
    rw [← Finset.smul_sum, canonicalSubperiodLiftedMeasure]
    congr 1
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro σ _
    exact sum_restrict_terminal_eq b v l hr radius regularity clearance anchorCap visitorCap baseline fill τ σ
  have hPathMap : μ.map (canonicalSubperiodPathSelectionPath b) = lift := by
    unfold μ deletionSigmaEnvironment
    have hf := measurable_canonicalSubperiodPathSelectionPath b
    rw [Measure.map_finset_sum' hf.aemeasurable, ← hSumW]
    apply Finset.sum_congr rfl
    intro j _
    change ((N • (P j).map (Sigma.mk j)).map (canonicalSubperiodPathSelectionPath b)) = N • W j
    rw [Measure.map_smul N hf.aemeasurable, Measure.map_map hf (measurableEmbedding_deletionSigmaMk j).measurable]
    exact congrArg (N • ·) (hPath j).map_eq
  have hSelectionMap : μ.map (canonicalSubperiodPathSelectionSelected b) = ν[q] := by
    have hf := measurable_canonicalSubperiodPathSelectionSelected b
    unfold μ deletionSigmaEnvironment
    rw [Measure.map_finset_sum' hf.aemeasurable]
    have hOne (j : J) :
        ((P j).map (Sigma.mk j)).map (canonicalSubperiodPathSelectionSelected b) =
        (A j).map (selectedTag b j) := by
      rw [Measure.map_map hf (measurableEmbedding_deletionSigmaMk j).measurable, ← (hSelection j).map_eq,
        Measure.map_map (measurable_selectedTag b j) (hSelection j).measurable]
      rfl
    simp_rw [Measure.map_smul _ hf.aemeasurable, hOne]
    unfold canonicalSubperiodSelectedLaw deletionSigmaEnvironment
    simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro F _
    unfold A OpenArmEndpointModel.augmentedExteriorMeasure
    rw [Measure.map_finset_sum' (measurable_selectedTag b ((τ, σ), F)).aemeasurable, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hTag : Measurable (fun p : SubperiodFrozenMarkExterior b F.val × UnfrozenMarkPositions b F.val ↦
        (p.1, s, p.2)) := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    rw [Measure.map_map (measurable_selectedTag b ((τ, σ), F)) hTag]
    rfl
  have hProb := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b v T hl hr hElapsed hZ
  have hμ : IsProbabilityMeasure μ := by
    have h := congrArg (fun ν : Measure Lift ↦ ν univ) hPathMap
    rw [Measure.map_apply (measurable_canonicalSubperiodPathSelectionPath b) MeasurableSet.univ,
      preimage_univ, hProb.measure_univ] at h
    exact ⟨h⟩
  refine ⟨μ, hμ, ⟨measurable_canonicalSubperiodPathSelectionPath b, hPathMap⟩,
    ⟨measurable_canonicalSubperiodPathSelectionSelected b, hSelectionMap⟩, ?_, ?_⟩
  swap
  · intro H hH
    exact deletionSigmaEnvironment_ae fun j ↦ (hPath j).quasiMeasurePreserving.ae (hH j)
  intro i
  let S : Set Paths := {p | canonicalSubperiodPathSelectionLost b i p}
  have hS := measurableSet_canonicalSubperiodPathSelectionLost b i
  have hf := measurable_canonicalSubperiodPathSelectionPath b
  apply Measure.le_iff.mpr
  intro C hC
  rw [Measure.map_apply hf hC, Measure.restrict_apply (hf hC), ← hSumW, Measure.smul_apply,
    smul_eq_mul, Measure.finsetSum_apply, Finset.mul_sum]
  unfold μ deletionSigmaEnvironment
  rw [Measure.finsetSum_apply]
  apply Finset.sum_le_sum
  intro j _
  have hJ := (measurableEmbedding_deletionSigmaMk (E := CanonicalSubperiodPathSelectionFibre b) j).measurable
  change (N • (P j).map (Sigma.mk j)) (canonicalSubperiodPathSelectionPath b ⁻¹' C ∩ S) ≤ _
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hJ ((hf hC).inter hS), Measure.smul_apply,
    smul_eq_mul, mul_left_comm (ENNReal.ofReal (6 * q))]
  apply mul_le_mul' le_rfl
  by_cases hj : i ∉ j.2.val
  · have hEq : (Sigma.mk j) ⁻¹' (canonicalSubperiodPathSelectionPath b ⁻¹' C ∩ S) =
        Prod.fst ⁻¹' C ∩ {p : CanonicalSubperiodPathSelectionFibre b j |
          p.2 ⟨(i, 0), hj⟩ = true ∨ p.2 ⟨(i, 1), hj⟩ = true} := by
      ext p
      exact ⟨fun ⟨hp, _, h⟩ ↦ ⟨hp, h⟩, fun ⟨hp, h⟩ ↦ ⟨hp, hj, h⟩⟩
    rw [hEq]
    have hp := (Measure.le_iff.mp (hLoss j ⟨i, hj⟩)) C hC
    rw [Measure.map_apply measurable_fst hC, Measure.restrict_apply (measurable_fst hC),
      Measure.smul_apply, smul_eq_mul] at hp
    exact hp
  · have hEq : (Sigma.mk j) ⁻¹' (canonicalSubperiodPathSelectionPath b ⁻¹' C ∩ S) = ∅ := by
      ext p
      simp [S, canonicalSubperiodPathSelectionLost, hj]
    rw [hEq, measure_empty]
    exact zero_le

/-- The normalized full-path and selected marginals, together with the
full-trajectory recording loss. -/
theorem exists_canonicalSubperiodPathSelectionLaw
    (hl : 0 < l) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (hRadius : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hSplit : ∀ (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
      (root : Fin b.particles) (hRoot : root ∉ F) (x : Torus b.side),
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε x x) :
    ∃ P : Measure Paths, IsProbabilityMeasure P ∧
      MeasurePreserving (canonicalSubperiodPathSelectionPath b) P lift ∧
      MeasurePreserving (canonicalSubperiodPathSelectionSelected b) P ν[q] ∧
      ∀ i : Fin b.particles,
        (P.restrict {p | canonicalSubperiodPathSelectionLost b i p}).map
          (canonicalSubperiodPathSelectionPath b) ≤ ENNReal.ofReal (6 * q) • lift := by
  obtain ⟨P, hProb, hPath, hSelected, hLoss, _⟩ :=
    exists_canonicalSubperiodPathSelectionLaw_supported b v T l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl hElapsed hZ hRadius hRange hε hq hq₁ hScale hqSmall hSplit
  exact ⟨P, hProb, hPath, hSelected, hLoss⟩

end
end BoseEinstein
