import BoseEinstein.DeletionTransportGoodSiteSelectionLoss
import BoseEinstein.OpenArmAugmentedCandidateLoss

/-! # Simultaneous passing-site loss in the physical retained Gibbs law -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {Z I O V E : Type*} [MeasurableSpace Z] [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V] [DecidableEq E] {A : V → Type*} [∀ v, MeasurableSpace (A v)]

/-- Under the actual augmented positive law, simultaneous loss at passing
fine sites costs one selection factor per site. The retained-count predicate
uses the same paired anchors as the routing environment. -/
theorem deletionAugmentedPassingLoss_le (L : SideLength) {m : ℕ} (hm : 0 < m)
    (model : Z → OpenArmEndpointModel I (Torus L) V E A)
    (ν : Measure (Z × (I → Torus L)))
    (base : Z × (I → Torus L) → ℝ≥0∞) (hBase : Measurable base)
    (Δ : ℕ) (hEnds : ∀ z e, e ∈ (model z).edges → ((model z).ends e).card = 2)
    (hDegree : ∀ z a, ((model z).edges.filter fun e ↦ a ∈ (model z).ends e).card ≤ Δ)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (Δ + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3)
    (hSel : ∀ s, Measurable (fun p : Z × (I → Torus L) ↦ (model p.1).selectionWeight q s p.2))
    (hMean : ∀ z u, base (z, u) ≠ 0 → ∀ e ∈ (model z).edges,
      (∫ a, (model z).deficit e (fun j ↦ a j.val) ∂(model z).sample u) ≤ ε)
    (pair : V → I) (hPair : ∀ z, (model z).pair = pair)
    (pairing : Z → I ≃ O) (incoming : Z → I → Torus L) (outgoing : Z → O → Torus L)
    (hIn : ∀ i, Measurable (fun z ↦ incoming z i))
    (hOut : ∀ i, Measurable (fun z ↦ outgoing z (pairing z i)))
    (S : Finset (Child m)) (passes : (Z × (I → Torus L)) → S → Prop)
    (hPass : ∀ j : S, MeasurableSet {p | passes p j})
    (C : (Z × (I → Torus L)) → S → Finset I) (K : ℕ) (K₀ : ℝ)
    (hCandidates : ∀ p, base p ≠ 0 → ∀ j : S, passes p j →
      K₀ ≤ ((C p j).card : ℝ) ∧ (deletionCandidateArms pair (C p j)).card ≤ K ∧
      ∀ i ∈ C p j, p.2 i ∈ torusTrimmedMeshCell L j.val (1 / 4) ∧
        torusDistance L (p.2 i) (incoming p.1 i) ≤ torusMeshWidth L m / 8 ∧
        torusDistance L (p.2 i) (outgoing p.1 (pairing p.1 i)) ≤ torusMeshWidth L m / 8) :
    let bad (z : Z) (s : V → Bool) (j : S) :=
      ((deletionRetainedSiteLabels L j.val ((model z).freePairs s) (pairing z) (incoming z) (outgoing z)
        (torusMeshWidth L m)).card : ℝ) < K₀
    let loss : Set (Z × ((V → Bool) × (I → Torus L))) :=
      {p | ∀ j : S, passes (p.1, p.2.2) j ∧ bad p.1 p.2.1 j}
    (OpenArmEndpointModel.augmentedExteriorMeasure model ν q base) loss ≤
      ENNReal.ofReal (((K : ℝ) * (3 * q)) ^ S.card) *
        (ν.withDensity (fun p ↦ base p * ENNReal.ofReal ((model p.1).interactionWeight p.2))) univ := by
  intro bad loss
  let Y := Z × ((V → Bool) × (I → Torus L))
  have hFree (z : Z) (s : V → Bool) : (model z).freePairs s = deletionFreePairsAfter Finset.univ pair s := by
    classical
    unfold OpenArmEndpointModel.freePairs deletionFreePairsAfter
    rw [hPair]
  have hMeasFree (i : I) : MeasurableSet {p : Y | i ∈ (model p.1).freePairs p.2.1} := by
    let T := {v : V | pair v = i}
    have hEq : {p : Y | i ∈ (model p.1).freePairs p.2.1} =
        ⋂ v : T, {p : Y | p.2.1 v.val = false} := by
      ext p
      simp only [mem_ofPred_eq, hFree, deletionFreePairsAfter, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_iInter, Subtype.forall, T]
    rw [hEq]
    exact MeasurableSet.iInter fun v ↦ measurableSet_eq_fun
      ((measurable_pi_apply v.val).comp measurable_snd.fst) measurable_const
  have hLoss : MeasurableSet loss := by
    have hEq : loss = ⋂ j : S, {p : Y | passes (p.1, p.2.2) j} ∩ {p : Y | bad p.1 p.2.1 j} := by
      ext p
      simp only [loss, mem_ofPred_eq, mem_iInter, mem_inter_iff]
      rfl
    rw [hEq]
    apply MeasurableSet.iInter
    intro j
    exact ((measurable_fst.prodMk measurable_snd.snd) (hPass j)).inter
      (measurableSet_lt (measurable_deletionRetainedSiteCount L (fun p : Y ↦ (model p.1).freePairs p.2.1)
        (fun p : Y ↦ pairing p.1) (fun p : Y ↦ incoming p.1) (fun p : Y ↦ outgoing p.1)
        j.val (torusMeshWidth L m) hMeasFree (fun i ↦ (hIn i).comp measurable_fst)
        (fun i ↦ (hOut i).comp measurable_fst)) measurable_const)
  let candidates (p : Z × (I → Torus L)) (j : S) :=
    if passes p j then deletionCandidateArms pair (C p j) else ∅
  have hDis (p : Z × (I → Torus L)) (hB : base p ≠ 0) :
      Pairwise fun j k : S ↦ Disjoint (candidates p j) (candidates p k) := by
    intro j k hne
    by_cases hj : passes p j
    · by_cases hk : passes p k
      · simp only [candidates, ite_eq_left hj, ite_eq_left hk]
        apply Finset.disjoint_left.mpr
        intro v hv hw
        have hne' : j.val ≠ k.val := fun h ↦ hne (Subtype.ext h)
        have hTrim := pairwise_disjoint_torusTrimmedMeshCell L hm (by norm_num : (0 : ℝ) ≤ 1 / 4) hne'
        exact Set.disjoint_left.mp hTrim
          ((hCandidates p hB j hj).2.2 _ ((Finset.mem_filter.mp hv).2)).1
          ((hCandidates p hB k hk).2.2 _ ((Finset.mem_filter.mp hw).2)).1
      · simp [candidates, hk]
    · simp [candidates, hj]
  have hCap (p : Z × (I → Torus L)) (hB : base p ≠ 0) (j : S) : (candidates p j).card ≤ K := by
    by_cases hj : passes p j
    · simpa only [candidates, ite_eq_left hj] using (hCandidates p hB j hj).2.1
    · simp [candidates, hj]
  have hCover (p : Z × (I → Torus L)) (hB : base p ≠ 0) (s : V → Bool) (hs : (p.1, s, p.2) ∈ loss)
      (j : S) : ∃ v ∈ candidates p j, s v = true := by
    obtain ⟨hj, hBad⟩ := hs j
    obtain ⟨hSize, _, hShort⟩ := hCandidates p hB j hj
    change ((deletionRetainedSiteLabels L j.val ((model p.1).freePairs s) (pairing p.1)
      (incoming p.1) (outgoing p.1) (torusMeshWidth L m)).card : ℝ) < K₀ at hBad
    rw [hFree] at hBad
    obtain ⟨v, hv, hs⟩ := deletionRetainedSite_bad_imp_selectedArm L hm j.val Finset.univ (C p j)
      (pairing p.1) (incoming p.1) (outgoing p.1) p.2 pair s hSize (Finset.subset_univ _) hShort hBad
    exact ⟨v, by simp [candidates, hj, deletionCandidateArms, hv], hs⟩
  simpa only [Fintype.card_coe] using OpenArmEndpointModel.augmentedExteriorMeasure_apply_le_of_candidate_losses
    model ν base hBase Δ hEnds hDegree hε hq hq₁ hScale hqSmall hSel hMean loss hLoss candidates K hDis hCap hCover

end
end BoseEinstein
