import BoseEinstein.OpenArmCanonicalSubperiodPairGraph
import BoseEinstein.OpenArmSubperiodFreezeSurvival
import BoseEinstein.DeletionTransportMutualArmDeficit

/-! # Bounded-degree cutoff graph for the physical subperiod pairs -/

namespace BoseEinstein.CanonicalSubperiodPair

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal BigOperators

noncomputable section

variable {b : Box} {Ω : Type*} [MeasurableSpace Ω]
variable (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
variable (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))

local notation "Arm" => CanonicalSubperiodLift b

/-- Anchor in the original labels, read from the exposed cut positions. -/
def observedAnchor (ω : Ω) (j : RemainingArm F) : Torus b.side :=
  D.anchorPosition ω (subperiodCanonicalAnchorTag τ σ j.val)

def anchorNeighbors (ω : Ω) (j : RemainingArm F) : Finset (Fin b.particles) := by
  classical
  exact Finset.univ.filter fun i ↦
    torusDistance b.side (observedAnchor D τ σ F ω j) (D.anchorPosition ω (i, j.val.2)) ≤ 50 * D.r

/-- Retain close same-half pairs whose endpoints pass the observed anchor
counts. The cap is built into the graph even on records with empty fibres. -/
def cutoffEdges (ω : Ω) : Finset (Edge τ σ F) := by
  classical
  exact Finset.univ.filter fun e ↦
    torusDistance b.side (observedAnchor D τ σ F ω (left τ σ F e))
      (observedAnchor D τ σ F ω (right τ σ F e)) ≤ 21 * D.r ∧
    (anchorNeighbors D τ σ F ω (left τ σ F e)).card ≤ D.anchorCap ∧
    (anchorNeighbors D τ σ F ω (right τ σ F e)).card ≤ D.anchorCap

theorem mem_cutoffEdges (ω : Ω) (e : Edge τ σ F) :
    e ∈ cutoffEdges D τ σ F ω ↔
      torusDistance b.side (observedAnchor D τ σ F ω (left τ σ F e))
        (observedAnchor D τ σ F ω (right τ σ F e)) ≤ 21 * D.r ∧
      (anchorNeighbors D τ σ F ω (left τ σ F e)).card ≤ D.anchorCap ∧
      (anchorNeighbors D τ σ F ω (right τ σ F e)).card ≤ D.anchorCap := by
  unfold cutoffEdges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def opposite (j : RemainingArm F) (e : Edge τ σ F) : RemainingArm F :=
  if j = left τ σ F e then right τ σ F e else left τ σ F e

private theorem incident_either {j : RemainingArm F} {e : Edge τ σ F} (h : j ∈ ends τ σ F e) :
    j = left τ σ F e ∨ j = right τ σ F e := by simpa only [ends, Finset.mem_insert, Finset.mem_singleton] using h

private theorem ends_eq_opposite {j : RemainingArm F} {e : Edge τ σ F} (h : j ∈ ends τ σ F e) :
    ends τ σ F e = {j, opposite τ σ F j e} := by
  rcases incident_either τ σ F h with hL | hR
  · simp only [ends, hL, opposite, ite_true]
  · simp only [ends, hR, opposite, (left_ne_right τ σ F e).symm, ite_false]
    exact Finset.pair_comm _ _

private theorem opposite_phase {j : RemainingArm F} {e : Edge τ σ F} (h : j ∈ ends τ σ F e) :
    (opposite τ σ F j e).val.2 = j.val.2 := by
  rcases incident_either τ σ F h with hL | hR
  · simp only [hL, opposite, ite_true, left_same_half, right_same_half]
  · simp only [hR, opposite, (left_ne_right τ σ F e).symm, ite_false, left_same_half, right_same_half]

private theorem anchorTag_injective :
    Function.Injective (subperiodCanonicalAnchorTag τ σ ∘ (Subtype.val : RemainingArm F → _)) := by
  intro j k h
  change subperiodCanonicalAnchorTag τ σ j.val = subperiodCanonicalAnchorTag τ σ k.val at h
  have hd := congrArg (fun p : Fin b.particles × Fin 2 ↦ p.2) h
  change j.val.2 = k.val.2 at hd
  have hp : (subperiodCanonicalAssignment τ σ j.val.2).symm j.val.1 =
      (subperiodCanonicalAssignment τ σ k.val.2).symm k.val.1 := congrArg Prod.fst h
  rw [← hd] at hp
  exact Subtype.ext (Prod.ext ((subperiodCanonicalAssignment τ σ j.val.2).symm.injective hp) hd)

/-- A same-half neighbor determines a distinct original anchor in the
actual 50r count. The cutoff graph therefore has the physical anchor cap
as its maximum degree. -/
theorem cutoffEdges_degree_le (ω : Ω) (hr : 0 ≤ D.r) (j : RemainingArm F) :
    ((cutoffEdges D τ σ F ω).filter fun e ↦ j ∈ ends τ σ F e).card ≤ D.anchorCap := by
  classical
  let E := (cutoffEdges D τ σ F ω).filter fun e ↦ j ∈ ends τ σ F e
  let f (e : Edge τ σ F) := (subperiodCanonicalAnchorTag τ σ (opposite τ σ F j e).val).1
  change E.card ≤ D.anchorCap
  by_cases hEmpty : E.Nonempty
  · obtain ⟨e₀, he₀⟩ := hEmpty
    have hE₀ := Finset.mem_filter.mp he₀
    have hCap := ((mem_cutoffEdges D τ σ F ω e₀).mp hE₀.1).2
    have hJ : (anchorNeighbors D τ σ F ω j).card ≤ D.anchorCap := by
      rcases incident_either τ σ F hE₀.2 with h | h
      · exact h ▸ hCap.1
      · exact h ▸ hCap.2
    refine (Finset.card_le_card_of_injOn f (t := anchorNeighbors D τ σ F ω j) ?_ ?_).trans hJ
    · intro e he
      obtain ⟨hCut, hEnds⟩ := Finset.mem_filter.mp he
      have hDist := ((mem_cutoffEdges D τ σ F ω e).mp hCut).1
      have hOpp : torusDistance b.side (observedAnchor D τ σ F ω j)
          (observedAnchor D τ σ F ω (opposite τ σ F j e)) ≤ 21 * D.r := by
        rcases incident_either τ σ F hEnds with h | h
        · simpa only [h, opposite, ite_true] using hDist
        · rw [h, opposite, ite_eq_right (left_ne_right τ σ F e).symm, torusDistance_comm]
          exact hDist
      have hSide := opposite_phase τ σ F hEnds
      have hAnchor : D.anchorPosition ω (f e, j.val.2) = observedAnchor D τ σ F ω (opposite τ σ F j e) := by
        rw [← hSide]
        rfl
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hAnchor]
      exact hOpp.trans (by linarith only [hr])
    · intro e he g hg hfg
      have he' := (Finset.mem_filter.mp he).2
      have hg' := (Finset.mem_filter.mp hg).2
      have hTag : subperiodCanonicalAnchorTag τ σ (opposite τ σ F j e).val =
          subperiodCanonicalAnchorTag τ σ (opposite τ σ F j g).val :=
        Prod.ext hfg ((opposite_phase τ σ F he').trans (opposite_phase τ σ F hg').symm)
      have hOpp := anchorTag_injective τ σ F hTag
      apply ends_injective τ σ F
      rw [ends_eq_opposite τ σ F he', ends_eq_opposite τ σ F hg', hOpp]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.card_empty]
    exact Nat.zero_le _

/-- The tag and real lifted pin agree with the physical anchor used to
construct the graph. This holds almost surely for the tagged pin kernels. -/
def FitsAnchor (ω : Ω) (j : RemainingArm F) (a : Arm) : Prop :=
  a.1 = subperiodCanonicalAnchorTag τ σ j.val ∧
    openArmPhysicalAnchor b.side a = observedAnchor D τ σ F ω j

private theorem confinement_and_cap_of_allowed
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (S : Finset (Fin b.particles)) (fill : Arm) (ω : Ω) (frozen : FrozenArm F → Arm)
    (j : RemainingArm F) (a : Arm) (hS : j.val.1 ∈ S) (hFit : FitsAnchor D τ σ F ω j a)
    (hAllowed : a ∈ (D.dynamicGeometry baseline).allowedArms S F D.markPosition fill (ω, frozen) j) :
    openArmPinnedSamplePath b.side D.duration a.2 ∈ deletionArmConfined b.side
      (observedAnchor D τ σ F ω j) (10 * D.r) ∧ (anchorNeighbors D τ σ F ω j).card ≤ D.anchorCap := by
  classical
  let C := (D.dynamicGeometry baseline).recordedContext ω F (D.markPosition ω) fill frozen
  let q := (a, D.markPosition ω j.val.1 j.val.2)
  have hPass : ¬ C.initialArmBad q := (hAllowed hS).1
  have hConf : ¬ C.armUnconfined a := fun h ↦ hPass (Or.inr (Or.inl h))
  have hCount : ¬ C.anchorCap < (C.originalAnchors.filter (C.anchorNeighbor a)).card :=
    fun h ↦ hPass (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hLift : a.2.2.2 ∈ openArmConfined D.duration a.2.1 a.2.2.1 (10 * D.r) := by
    change ¬ a.2.2.2 ∉ openArmConfined D.duration a.2.1 a.2.2.1 (10 * D.r) at hConf
    exact not_not.mp hConf
  refine ⟨?_, ?_⟩
  · intro s
    rw [openArmPinnedSamplePath_apply, ← hFit.2]
    exact torusDistance_projected_leg_le_of_confined b.side hLift s
  · let f (i : Fin b.particles) : OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles) := .inl (i, j.val.2)
    refine (Finset.card_le_card_of_injOn f (t := C.originalAnchors.filter (C.anchorNeighbor a)) ?_ ?_).trans
      (Nat.le_of_not_gt hCount)
    · intro i hi
      have hDist : torusDistance b.side (observedAnchor D τ σ F ω j) (D.anchorPosition ω (i, j.val.2)) ≤ 50 * D.r :=
        (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨(i, j.val.2), Finset.mem_univ _, rfl⟩
      · change (if a.1.2 = 0 then 0 else 2) = (if j.val.2 = 0 then 0 else 2) ∧
          torusDistance b.side (openArmPhysicalAnchor b.side a) (D.anchorPosition ω (i, j.val.2)) ≤ 50 * D.r
        rw [hFit.2]
        exact ⟨by rw [hFit.1]; rfl, hDist⟩
    · intro i _ k _ h
      exact congrArg Prod.fst (Sum.inl.inj h)

private def wholeInterval : OpenArmCutInterval := ⟨0, 1, zero_lt_one⟩

/-- Omitted physical comparisons have zero deficit on the accepted lifts.
The range premise is exactly the interaction support bound against the
freezing radius. -/
theorem deficit_eq_zero_of_not_mem_cutoffEdges (v : Interaction)
    (hRange : confinementRange v ≤ D.r)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : Arm) (ω : Ω) (frozen : FrozenArm F → Arm) (u : RemainingArm F → Arm)
    (hFit : ∀ j, FitsAnchor D τ σ F ω j (u j))
    (hPass : ∀ j, u j ∈ (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill (ω, frozen) j)
    (e : Edge τ σ F) (he : e ∉ cutoffEdges D τ σ F ω) :
    deficit τ σ F v D.duration e (fun j ↦ u j.val) = 0 := by
  have hEnds (j : RemainingArm F) := confinement_and_cap_of_allowed D τ σ F baseline Finset.univ fill ω frozen j
    (u j) (Finset.mem_univ _) (hFit j) (hPass j)
  have hL := hEnds (left τ σ F e)
  have hR := hEnds (right τ σ F e)
  have hFar : 21 * D.r < torusDistance b.side (observedAnchor D τ σ F ω (left τ σ F e))
      (observedAnchor D τ σ F ω (right τ σ F e)) :=
    lt_of_not_ge fun h ↦ he ((mem_cutoffEdges D τ σ F ω e).mpr ⟨h, hL.2, hR.2⟩)
  let times := wholeInterval.comparisonTimes wholeInterval D.duration
  have hPhase : ∀ᵐ p ∂times.phase, ∃ n, p ∈ times.overlap n :=
    (wholeInterval.phase_ae_overlap_zero wholeInterval D.duration).mono (fun _ h ↦ ⟨0, h⟩)
  exact openArmCanonicalPairDeficit_eq_zero_of_anchorDistance b.side v times hPhase _ _ _ hL.1 hR.1
    (by linarith only [hRange, hFar])

theorem prod_deficit_complements_eq_cutoff (v : Interaction) (hRange : confinementRange v ≤ D.r)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : Arm) (ω : Ω) (frozen : FrozenArm F → Arm) (u : RemainingArm F → Arm)
    (hFit : ∀ j, FitsAnchor D τ σ F ω j (u j))
    (hPass : ∀ j, u j ∈ (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill (ω, frozen) j) :
    (∏ e : Edge τ σ F, ENNReal.ofReal (1 - deficit τ σ F v D.duration e (fun j ↦ u j.val))) =
      ∏ e ∈ cutoffEdges D τ σ F ω, ENNReal.ofReal (1 - deficit τ σ F v D.duration e (fun j ↦ u j.val)) := by
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro e _ he
  rw [deficit_eq_zero_of_not_mem_cutoffEdges D τ σ F v hRange baseline fill ω frozen u hFit hPass e he,
    sub_zero, ENNReal.ofReal_one]

end
end BoseEinstein.CanonicalSubperiodPair
