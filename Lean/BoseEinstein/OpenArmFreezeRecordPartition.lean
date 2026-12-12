import BoseEinstein.OpenArmFreezeExposePaths

/-! # Recording every terminal freezing branch in one measure space -/

namespace BoseEinstein.OpenArmFreezeContext

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {I A X P V Ω : Type*} [Fintype I] [DecidableEq I] [DecidableEq P] [DecidableEq V]
  [MeasurableSpace A] [MeasurableSpace Ω]

/-- The terminal set, the sampled exterior and frozen trajectories, and
the trajectories that remain. Different terminal sets have different
coordinate types. -/
abbrev FreezeOutcome (Ω : Type*) (A : Type*) (S : Finset I) :=
  Σ F : S.powerset, (Ω × (FrozenArm F.val → A)) × (RemainingArm F.val → A)

def tagFreezeOutcome (S : Finset I) (F : S.powerset)
    (p : (Ω × (FrozenArm F.val → A)) × (RemainingArm F.val → A)) : FreezeOutcome Ω A S :=
  ⟨F, p⟩

/-- Read the terminal set from the original path sample. -/
def terminalArmSet (C : Ω → OpenArmFreezeContext I A X P V) (S : Finset I) (ends : Ω → I → Fin 2 → X)
    (p : Ω × ((I × Fin 2) → A)) : Finset I :=
  (C p.1).rules.final S (fun i s ↦ (p.2 (i, s), ends p.1 i s))

/-- Expose the terminal set and move the frozen paths into their own
coordinates, keeping all data needed to recover the original path sample. -/
def observeFreezeOutcome (C : Ω → OpenArmFreezeContext I A X P V) (S : Finset I) (ends : Ω → I → Fin 2 → X)
    (p : Ω × ((I × Fin 2) → A)) : FreezeOutcome Ω A S := by
  let F : S.powerset := ⟨terminalArmSet C S ends p, Finset.mem_powerset.mpr
    ((C p.1).rules.frozenAt_subset S (fun i s ↦ (p.2 (i, s), ends p.1 i s)) S.card)⟩
  exact ⟨F, exposeFrozenArmArray F.val p⟩

omit [Fintype I] in
theorem observeFreezeOutcome_eq_of_terminalArmSet
    (C : Ω → OpenArmFreezeContext I A X P V) (S : Finset I) (ends : Ω → I → Fin 2 → X)
    (F : S.powerset) {p : Ω × ((I × Fin 2) → A)} (hF : terminalArmSet C S ends p = F.val) :
    observeFreezeOutcome C S ends p = tagFreezeOutcome S F (exposeFrozenArmArray F.val p) := by
  let G : S.powerset := (observeFreezeOutcome C S ends p).1
  have hGF : G = F := Subtype.ext hF
  change tagFreezeOutcome S G (exposeFrozenArmArray G.val p) = _
  rw [hGF]

/-- Discard the frozen-set tag and reassemble the original path array. -/
def forgetFreezeOutcome (S : Finset I) (r : FreezeOutcome Ω A S) : Ω × ((I × Fin 2) → A) :=
  (exposeFrozenArmArray r.1.val).symm r.2

omit [Fintype I] in
theorem forgetFreezeOutcome_observe (C : Ω → OpenArmFreezeContext I A X P V) (S : Finset I)
    (ends : Ω → I → Fin 2 → X) (p : Ω × ((I × Fin 2) → A)) :
    forgetFreezeOutcome S (observeFreezeOutcome C S ends p) = p :=
  (exposeFrozenArmArray (terminalArmSet C S ends p)).symm_apply_apply p

omit [Fintype I] in
theorem measurable_forgetFreezeOutcome (S : Finset I) : Measurable (forgetFreezeOutcome (Ω := Ω) (A := A) S) :=
  Measurable.of_comap_le (le_iInf fun F ↦
    MeasurableSpace.comap_le_iff_le_map.mpr (exposeFrozenArmArray F.val).symm.measurable)

omit [Fintype I] in
/-- The revealed terminal data reconstruct every freezing round, including
the order in which the recorded labels were frozen. -/
theorem frozenAt_eq_of_observed_terminalArmSet (C : Ω → OpenArmFreezeContext I A X P V)
    (S : Finset I) (ends : Ω → I → Fin 2 → X) (p : Ω × ((I × Fin 2) → A))
    (F : S.powerset) (hF : terminalArmSet C S ends p = F.val) (fill : A) (n : ℕ) :
    let a := exposeFrozenArmArray F.val p
    (C p.1).rules.frozenAt S (fun i s ↦ (p.2 (i, s), ends p.1 i s)) n =
      (C p.1).rules.frozenAt F.val (splitArmRecord F.val (ends p.1) a.1.2 (fun _ ↦ fill)) n := by
  intro a
  let d : I → OpenArmFreezeRecord A X := fun i s ↦ (p.2 (i, s), ends p.1 i s)
  have hFinal : (C p.1).rules.final S d = F.val := hF
  have hPass : (C p.1).rules.SurvivorsPass S F.val d :=
    hFinal ▸ (C p.1).rules.survivorsPass_final S d
  have hSub : F.val ⊆ S := Finset.mem_powerset.mp F.property
  have hRecords (i : I) (hi : i ∈ F.val) :
      d i = splitArmRecord F.val (ends p.1) a.1.2 (fun _ ↦ fill) i := by
    exact (congrFun (splitArmRecord_splitArmArray F.val (ends p.1) p.2) i).symm.trans
      (splitArmRecord_agrees_frozen F.val (ends p.1) a.1.2 _ _ i hi)
  exact ((C p.1).rules.frozenAt_eq_of_survivorsPass hSub hPass n).trans
    ((C p.1).rules.frozenAt_congr_records hRecords n)

omit [Fintype I] [DecidableEq I] in
private theorem measurable_freezeOutcome_mk (S : Finset I) (F : S.powerset) :
    Measurable (tagFreezeOutcome (Ω := Ω) (A := A) S F) :=
  Measurable.of_le_map (iInf_le _ F)

omit [Fintype I] in
private theorem observeFreezeOutcome_preimage (C : Ω → OpenArmFreezeContext I A X P V) (S : Finset I)
    (ends : Ω → I → Fin 2 → X) (T : Set (FreezeOutcome Ω A S)) :
    observeFreezeOutcome C S ends ⁻¹' T = ⋃ F : S.powerset,
      (tagFreezeOutcome S F ∘ exposeFrozenArmArray (Ω := Ω) (A := A) F.val) ⁻¹' T ∩
        {p | terminalArmSet C S ends p = F.val} := by
  ext p
  simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, Function.comp_apply]
  constructor
  · intro hp
    let F : S.powerset := (observeFreezeOutcome C S ends p).1
    have hF : terminalArmSet C S ends p = F.val := rfl
    exact ⟨F, (observeFreezeOutcome_eq_of_terminalArmSet C S ends F hF) ▸ hp, hF⟩
  · rintro ⟨F, hp, hF⟩
    exact (observeFreezeOutcome_eq_of_terminalArmSet C S ends F hF).symm ▸ hp

omit [Fintype I] in
theorem measurable_observeFreezeOutcome (C : Ω → OpenArmFreezeContext I A X P V) (S : Finset I)
    (ends : Ω → I → Fin 2 → X)
    (hEvent : ∀ F : S.powerset, MeasurableSet {p | terminalArmSet C S ends p = F.val}) :
    Measurable (observeFreezeOutcome C S ends) := by
  intro T hT
  rw [observeFreezeOutcome_preimage]
  exact MeasurableSet.iUnion fun F ↦
    (((measurable_freezeOutcome_mk S F).comp (exposeFrozenArmArray F.val).measurable) hT).inter (hEvent F)

omit [Fintype I] in
/-- The frozen-history law is the sum of the slice laws over all possible
terminal sets. This identity retains the random record, rather than fixing
its continuous values in the original measure. -/
theorem map_observeFreezeOutcome_eq_sum (C : Ω → OpenArmFreezeContext I A X P V) (S : Finset I)
    (ends : Ω → I → Fin 2 → X) (ν : Measure (Ω × ((I × Fin 2) → A)))
    (hEvent : ∀ F : S.powerset, MeasurableSet {p | terminalArmSet C S ends p = F.val})
    (K : (F : S.powerset) → Measure ((Ω × (FrozenArm F.val → A)) × (RemainingArm F.val → A)))
    (hSlice : ∀ F : S.powerset,
      (ν.restrict {p | terminalArmSet C S ends p = F.val}).map (exposeFrozenArmArray F.val) = K F) :
    ν.map (observeFreezeOutcome C S ends) = ∑ F : S.powerset, (K F).map (tagFreezeOutcome S F) := by
  ext T hT
  let E (F : S.powerset) :=
    (tagFreezeOutcome S F ∘ exposeFrozenArmArray (Ω := Ω) (A := A) F.val) ⁻¹' T ∩
      {p | terminalArmSet C S ends p = F.val}
  have hMk (F : S.powerset) : Measurable (tagFreezeOutcome S F ∘ exposeFrozenArmArray (Ω := Ω) (A := A) F.val) :=
    (measurable_freezeOutcome_mk S F).comp (exposeFrozenArmArray F.val).measurable
  have hE (F : S.powerset) : MeasurableSet (E F) := (hMk F hT).inter (hEvent F)
  have hDisjoint : Pairwise (fun F G ↦ Disjoint (E F) (E G)) := by
    intro F G hFG
    apply disjoint_left.mpr
    rintro p ⟨_, hF⟩ ⟨_, hG⟩
    exact hFG (Subtype.ext (hF.symm.trans hG))
  rw [Measure.map_apply (measurable_observeFreezeOutcome C S ends hEvent) hT,
    observeFreezeOutcome_preimage, measure_iUnion hDisjoint hE, tsum_fintype, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro F _
  rw [← hSlice F, Measure.map_map (measurable_freezeOutcome_mk S F) (exposeFrozenArmArray F.val).measurable,
    Measure.map_apply (hMk F) hT, Measure.restrict_apply (hMk F hT)]

omit [Fintype I] in
/-- Forgetting the records of the complete measurable history recovers the
original law exactly. -/
theorem map_forgetFreezeOutcome_map_observe (C : Ω → OpenArmFreezeContext I A X P V) (S : Finset I)
    (ends : Ω → I → Fin 2 → X) (ν : Measure (Ω × ((I × Fin 2) → A)))
    (hEvent : ∀ F : S.powerset, MeasurableSet {p | terminalArmSet C S ends p = F.val}) :
    (ν.map (observeFreezeOutcome C S ends)).map (forgetFreezeOutcome S) = ν := by
  rw [Measure.map_map (measurable_forgetFreezeOutcome S) (measurable_observeFreezeOutcome C S ends hEvent)]
  have hId : forgetFreezeOutcome S ∘ observeFreezeOutcome C S ends = id :=
    funext (forgetFreezeOutcome_observe C S ends)
  rw [hId, Measure.map_id]

end
end BoseEinstein.OpenArmFreezeContext
