import BoseEinstein.OpenArmLocalVertexFreezeSections
import BoseEinstein.OpenArmFreezeHistoryDisintegration
import BoseEinstein.OpenArmFreezeRecordPartition

/-! # Weighted disintegration with vertices revealed by frozen owners -/
namespace BoseEinstein.OpenArmLocalVertexFreezeGeometry

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable {Ω I B P V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
  [DecidableEq I] [DecidableEq P] [DecidableEq V] {L : SideLength}
  (G : OpenArmLocalVertexFreezeGeometry Ω I B P V L)

private abbrev Arm (B : Type*) := OpenArmPhysicalArm B

/-- Terminal event using the bath reconstructed from the actual path records. -/
def terminalSet (S : Finset I) (ends : Ω → I → Fin 2 → Torus L)
    (p : Ω × ((I × Fin 2) → Arm B)) : Finset I :=
  (G.rules p.1).final S (fun i s ↦ (p.2 (i, s), ends p.1 i s))

theorem terminalSet_subset (S : Finset I) (ends : Ω → I → Fin 2 → Torus L)
    (p : Ω × ((I × Fin 2) → Arm B)) : G.terminalSet S ends p ⊆ S :=
  (G.rules p.1).frozenAt_subset S (fun i s ↦ (p.2 (i, s), ends p.1 i s)) S.card

def validRecords (S F : Finset I) (ends : Ω → I → Fin 2 → Torus L) (fill : Arm B) :
    Set (Ω × (FrozenArm F → Arm B)) :=
  {z | z.2 ∈ (G.recordedContext z.1 F (ends z.1) fill z.2).recordedSectionValid S F (ends z.1) fill}

def allowedArms (S F : Finset I) (ends : Ω → I → Fin 2 → Torus L) (fill : Arm B)
    (z : Ω × (FrozenArm F → Arm B)) (j : RemainingArm F) : Set (Arm B) :=
  (G.recordedContext z.1 F (ends z.1) fill z.2).recordedSectionArmAllowed S F (ends z.1) fill z.2 j

theorem terminalSet_event_eq_sections {S F : Finset I} (hFS : F ⊆ S)
    (ends : Ω → I → Fin 2 → Torus L) (fill : Arm B) :
    {p | G.terminalSet S ends p = F} = exposeFrozenArmArray F ⁻¹'
      {p | p.1 ∈ G.validRecords S F ends fill ∧ p.2 ∈ univ.pi (G.allowedArms S F ends fill p.1)} := by
  ext p
  let q := splitArmArray (A := Arm B) F p.2
  change (G.rules p.1).final S (fun i s ↦ (p.2 (i, s), ends p.1 i s)) = F ↔
    (p.1, q.1) ∈ G.validRecords S F ends fill ∧ q.2 ∈ univ.pi (G.allowedArms S F ends fill (p.1, q.1))
  rw [← splitArmRecord_splitArmArray F (ends p.1) p.2]
  exact G.final_splitArmRecord_iff p.1 hFS (ends p.1) fill q.1 q.2

variable [Fintype I] [DiscreteMeasurableSpace B] [Fintype B] [Fintype P] [Fintype V]

theorem measurableSet_terminalSet_eq {S F : Finset I} (hFS : F ⊆ S)
    (ends : Ω → I → Fin 2 → Torus L) (he : Measurable ends) (fill : Arm B) :
    MeasurableSet {p | G.terminalSet S ends p = F} := by
  rw [G.terminalSet_event_eq_sections hFS ends fill]
  apply (exposeFrozenArmArray F).measurable
  have hRectangle : ∀ j : RemainingArm F, MeasurableSet
      {p : (Ω × (FrozenArm F → Arm B)) × (RemainingArm F → Arm B) |
        p.2 j ∈ G.allowedArms S F ends fill p.1 j} := by
    intro j
    let project (p : (Ω × (FrozenArm F → Arm B)) × (RemainingArm F → Arm B)) := (p.1, p.2 j)
    have hProject : Measurable project := measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
    exact hProject (G.measurableSet_recordedSectionArmAllowed S F ends he fill j)
  simp only [mem_univ_pi, ofPred_and, ofPred_forall]
  exact (((G.measurableSet_recordedSectionValid S F ends he fill).preimage measurable_fst).inter
    (MeasurableSet.iInter hRectangle))

/-- The physical terminal branch disintegrates with the actual frozen bath
appearing in the individual arm tests. -/
theorem map_weighted_restrict_terminalSet_eq {S F : Finset I} (hFS : F ⊆ S)
    (ends : Ω → I → Fin 2 → Torus L) (he : Measurable ends) (fill : Arm B)
    (ν : Measure Ω) [SFinite ν] (κ : (I × Fin 2) → Kernel Ω (Arm B)) [∀ j, IsMarkovKernel (κ j)]
    (w : RemainingArm F → ((Ω × (FrozenArm F → Arm B)) × Arm B) → ℝ≥0∞)
    (hw : ∀ j, Measurable (w j)) (hBound : ∀ j p, w j p ≤ 1)
    {W : (Ω × ((I × Fin 2) → Arm B)) → ℝ≥0∞}
    {D : (Ω × (FrozenArm F → Arm B)) → ℝ≥0∞}
    {J : ((Ω × (FrozenArm F → Arm B)) × (RemainingArm F → Arm B)) → ℝ≥0∞}
    (hD : Measurable D) (hJ : Measurable J)
    (hFactor : ∀ p, G.terminalSet S ends p = F →
      let z := exposeFrozenArmArray F p
      W p = (∏ j, w j (z.1, z.2 j)) * (D z.1 * J z)) :
    let record := ν ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)
    let live := (openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)).comap Prod.fst measurable_fst
    let survivor := live.withDensity (fun z y ↦
      (univ.pi (G.allowedArms S F ends fill z)).indicator (fun a ↦ ∏ j, w j (z, a j)) y)
    (((ν ⊗ₘ openArmProductKernel κ).withDensity W).restrict {p | G.terminalSet S ends p = F}).map
        (exposeFrozenArmArray F) =
      (((record.restrict (G.validRecords S F ends fill)).withDensity D) ⊗ₘ survivor).withDensity J := by
  have law := map_restrict_eq_compProd_of_sections ν κ (G.validRecords S F ends fill)
    (G.allowedArms S F ends fill) {p | G.terminalSet S ends p = F}
    (G.measurableSet_recordedSectionValid S F ends he fill)
    (G.measurableSet_recordedSectionArmAllowed S F ends he fill) w hw hBound
    (G.terminalSet_event_eq_sections hFS ends fill)
  convert law.2.2 hD hJ (fun p hp ↦ hFactor p hp) using 1
  congr!

/-- Retain the dynamic terminal tag together with both parts of its path record. -/
def observe (S : Finset I) (ends : Ω → I → Fin 2 → Torus L)
    (p : Ω × ((I × Fin 2) → Arm B)) : FreezeOutcome Ω (Arm B) S :=
  let F : S.powerset := ⟨G.terminalSet S ends p, Finset.mem_powerset.mpr (G.terminalSet_subset S ends p)⟩
  tagFreezeOutcome S F (exposeFrozenArmArray F.val p)

omit [Fintype I] [DiscreteMeasurableSpace B] [Fintype B] [Fintype P] [Fintype V] in
private theorem observe_eq_of_terminalSet (S : Finset I) (ends : Ω → I → Fin 2 → Torus L)
    (F : S.powerset) {p : Ω × ((I × Fin 2) → Arm B)} (hF : G.terminalSet S ends p = F.val) :
    G.observe S ends p = tagFreezeOutcome S F (exposeFrozenArmArray F.val p) := by
  let F' : S.powerset := (G.observe S ends p).1
  have h : F' = F := Subtype.ext hF
  change tagFreezeOutcome S F' (exposeFrozenArmArray F'.val p) = _
  rw [h]

omit [Fintype I] [DiscreteMeasurableSpace B] [Fintype B] [Fintype P] [Fintype V] in
private theorem observe_preimage (S : Finset I) (ends : Ω → I → Fin 2 → Torus L)
    (T : Set (FreezeOutcome Ω (Arm B) S)) : G.observe S ends ⁻¹' T =
      ⋃ F : S.powerset, (tagFreezeOutcome S F ∘ exposeFrozenArmArray (Ω := Ω) (A := Arm B) F.val) ⁻¹' T ∩
        {p | G.terminalSet S ends p = F.val} := by
  ext p
  simp only [mem_iUnion, mem_preimage, mem_inter_iff, Function.comp_apply, mem_ofPred_eq]
  constructor
  · intro hp
    exact ⟨(G.observe S ends p).1, hp, rfl⟩
  · rintro ⟨F, hp, hF⟩
    rwa [G.observe_eq_of_terminalSet S ends F hF]

/-- The recorded terminal set and both parts of its dynamic path record are
jointly measurable. -/
theorem measurable_observe (S : Finset I) (ends : Ω → I → Fin 2 → Torus L) (he : Measurable ends)
    (fill : Arm B) : Measurable (G.observe S ends) := by
  intro T hT
  rw [G.observe_preimage S ends]
  refine MeasurableSet.iUnion fun F ↦ ?_
  have hTag : Measurable (tagFreezeOutcome (Ω := Ω) (A := Arm B) S F) :=
    Measurable.of_le_map (iInf_le _ F)
  exact ((hTag.comp (exposeFrozenArmArray F.val).measurable) hT).inter
    (G.measurableSet_terminalSet_eq (Finset.mem_powerset.mp F.property) ends he fill)

/-- Sum the dynamic weighted slices over the mutually exclusive freezing
outcomes and keep the terminal tag as part of the observation. -/
theorem map_observe_eq_sum (S : Finset I) (ends : Ω → I → Fin 2 → Torus L) (he : Measurable ends)
    (fill : Arm B) (μ : Measure (Ω × ((I × Fin 2) → Arm B)))
    (K : (F : S.powerset) → Measure ((Ω × (FrozenArm F.val → Arm B)) × (RemainingArm F.val → Arm B)))
    (hSlice : ∀ F : S.powerset,
      (μ.restrict {p | G.terminalSet S ends p = F.val}).map (exposeFrozenArmArray F.val) = K F) :
    μ.map (G.observe S ends) = ∑ F : S.powerset, (K F).map (tagFreezeOutcome S F) := by
  let E (F : S.powerset) := {p | G.terminalSet S ends p = F.val}
  let record (F : S.powerset) := tagFreezeOutcome S F ∘ exposeFrozenArmArray (Ω := Ω) (A := Arm B) F.val
  have hE (F : S.powerset) : MeasurableSet (E F) :=
    G.measurableSet_terminalSet_eq (Finset.mem_powerset.mp F.property) ends he fill
  have hTag (F : S.powerset) : Measurable (tagFreezeOutcome (Ω := Ω) (A := Arm B) S F) :=
    Measurable.of_le_map (iInf_le _ F)
  have hRecord (F : S.powerset) : Measurable (record F) :=
    (hTag F).comp (exposeFrozenArmArray F.val).measurable
  have hPre (T : Set (FreezeOutcome Ω (Arm B) S)) : G.observe S ends ⁻¹' T =
      ⋃ F : S.powerset, record F ⁻¹' T ∩ E F := G.observe_preimage S ends T
  ext T hT
  have hDisjoint : Pairwise (fun F G' ↦ Disjoint (record F ⁻¹' T ∩ E F) (record G' ⁻¹' T ∩ E G')) := by
    intro F G' hn
    apply disjoint_left.mpr
    rintro p ⟨_, hF⟩ ⟨_, hG⟩
    exact hn (Subtype.ext (hF.symm.trans hG))
  rw [Measure.map_apply (G.measurable_observe S ends he fill) hT, hPre,
    measure_iUnion hDisjoint (fun F ↦ (hRecord F hT).inter (hE F)),
    tsum_fintype, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro F _
  rw [← hSlice F, Measure.map_map (hTag F) (exposeFrozenArmArray F.val).measurable,
    Measure.map_apply (hRecord F) hT, Measure.restrict_apply (hRecord F hT)]

end
end BoseEinstein.OpenArmLocalVertexFreezeGeometry
