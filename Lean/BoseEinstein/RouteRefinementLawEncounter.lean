import BoseEinstein.RouteRefinementLawGeometry
import BoseEinstein.RouteRefinementLawPair
import BoseEinstein.GoodSiteRoutingNeighborhood
import BoseEinstein.RouteEncounterMoment
import BoseEinstein.RouteEncounterColoringPairs

/-!
# Encounters between two sampled routes

The two paths are sampled independently even when their parent sequences
overlap. The encounter count is a sum over neighboring parent pairs.
-/

namespace BoseEinstein.GoodSiteRouting

open Finset

variable {n b m k : ℕ}

structure EncounterRefinement (n b m k : ℕ) where
  first : RefinementData n b m
  second : RefinementData n b k
  hb : 4 ≤ b
  a₁ : first.waypointSet 0
  z₁ : first.waypointSet (Fin.last m)
  a₂ : second.waypointSet 0
  z₂ : second.waypointSet (Fin.last k)

namespace EncounterRefinement

variable (D : EncounterRefinement n b m k)

abbrev ParentPair (m k : ℕ) := Fin (m + 1) × Fin (k + 1)

abbrev Index (m k : ℕ) := RefinementData.DrawIndex m ⊕ RefinementData.DrawIndex k

abbrev Draw := Sum.elim D.first.Draw D.second.Draw

abbrev Sample := (d : Index m k) → D.Draw d

noncomputable def firstSupport (i : Fin (m + 1)) (ω : D.first.Sample) : Finset (Child b) :=
  (D.first.localSupport D.hb D.a₁ D.z₁ i ω).toFinset

noncomputable def secondSupport (i : Fin (k + 1)) (ω : D.second.Sample) : Finset (Child b) :=
  (D.second.localSupport D.hb D.a₂ D.z₂ i ω).toFinset

noncomputable def childNear (ij : ParentPair m k) (y : Child b) : Finset (Child b) := by
  classical
  exact univ.filter fun x ↦ PeriodicNear 1 (finePoint (D.second.parent ij.2, y))
    (finePoint (D.first.parent ij.1, x))

theorem childNear_card (ij : ParentPair m k) (y : Child b) : (D.childNear ij y).card ≤ 27 := by
  classical
  rw [← Set.ncard_coe_finset]
  have he : (D.childNear ij y : Set (Child b)) = {x | PeriodicNear 1
      (finePoint (D.second.parent ij.2, y)) (finePoint (D.first.parent ij.1, x))} := by
    ext x
    simp [childNear]
  rw [he]
  exact periodicNear_in_parent_card 1 (D.first.parent ij.1) (finePoint (D.second.parent ij.2, y))

noncomputable def parentPairs : Finset (ParentPair m k) := by
  classical
  exact univ.filter fun ij ↦ PeriodicNear 1 (D.first.parent ij.1) (D.second.parent ij.2)

theorem mem_parentPairs (ij : ParentPair m k) : ij ∈ D.parentPairs ↔
    PeriodicNear 1 (D.first.parent ij.1) (D.second.parent ij.2) := by
  classical
  simp [parentPairs]

theorem first_degree (i : Fin (m + 1)) : (D.parentPairs.filter (fun ij ↦ ij.1 = i)).card ≤ 27 := by
  classical
  let S := D.parentPairs.filter (fun ij ↦ ij.1 = i)
  let T := {q | PeriodicNear 1 (D.first.parent i) q}
  have hmap : Set.MapsTo (fun ij : ParentPair m k ↦ D.second.parent ij.2) S T := by
    intro ij hij
    obtain ⟨hp, he⟩ := mem_filter.mp hij
    change PeriodicNear 1 (D.first.parent i) (D.second.parent ij.2)
    simpa only [he] using (D.mem_parentPairs ij).mp hp
  have hinj : Set.InjOn (fun ij : ParentPair m k ↦ D.second.parent ij.2) S := by
    intro ij hij u hu h
    exact Prod.ext ((mem_filter.mp hij).2.trans (mem_filter.mp hu).2.symm) (D.second.injective_parent h)
  exact (Set.ncard_coe_finset S ▸ Set.ncard_le_ncard_of_injOn _ hmap hinj).trans (periodicNear_card 1 _)

theorem second_degree (j : Fin (k + 1)) : (D.parentPairs.filter (fun ij ↦ ij.2 = j)).card ≤ 27 := by
  classical
  let S := D.parentPairs.filter (fun ij ↦ ij.2 = j)
  let T := {p | PeriodicNear 1 (D.second.parent j) p}
  have hmap : Set.MapsTo (fun ij : ParentPair m k ↦ D.first.parent ij.1) S T := by
    intro ij hij
    obtain ⟨hp, he⟩ := mem_filter.mp hij
    change PeriodicNear 1 (D.second.parent j) (D.first.parent ij.1)
    simpa only [he] using ((D.mem_parentPairs ij).mp hp).symm
  have hinj : Set.InjOn (fun ij : ParentPair m k ↦ D.first.parent ij.1) S := by
    intro ij hij u hu h
    exact Prod.ext (D.first.injective_parent h) ((mem_filter.mp hij).2.trans (mem_filter.mp hu).2.symm)
  exact (Set.ncard_coe_finset S ▸ Set.ncard_le_ncard_of_injOn _ hmap hinj).trans (periodicNear_card 1 _)

noncomputable def encounter (ij : ParentPair m k) (ω : D.Sample) : ℕ :=
  routeEncounterCount (D.firstSupport ij.1 (fun d ↦ ω (.inl d)))
    (D.secondSupport ij.2 (fun d ↦ ω (.inr d))) (D.childNear ij)

theorem secondSupport_card (j : Fin (k + 1)) (ω : D.second.Sample) :
    (D.secondSupport j ω).card ≤ 379 * b := by
  refine (List.toFinset_card_le _).trans ((D.second.local_support_length D.hb D.a₂ D.z₂ j ω).trans ?_)
  have := D.hb
  omega

theorem encounter_le (ij : ParentPair m k) (ω : D.Sample) : D.encounter ij ω ≤ 10233 * b := by
  classical
  let V := D.secondSupport ij.2 (fun d ↦ ω (.inr d))
  change (∑ y ∈ V, ((D.childNear ij y) ∩ D.firstSupport ij.1 (fun d ↦ ω (.inl d))).card) ≤ _
  calc
    _ ≤ ∑ _y ∈ V, 27 := by
      refine sum_le_sum fun y _ ↦ (card_le_card ?_).trans (D.childNear_card ij y)
      exact inter_subset_left
    _ = V.card * 27 := by simp
    _ ≤ 10233 * b := by
      have hc : V.card ≤ 379 * b := D.secondSupport_card ij.2 (fun d ↦ ω (.inr d))
      omega

theorem encounter_congr (ij : ParentPair m k) (ω ω' : D.Sample)
    (h : ∀ d ∈ routeEncounterDraws m k ij, ω d = ω' d) : D.encounter ij ω = D.encounter ij ω' := by
  have h₁ := D.first.localSupport_congr D.hb D.a₁ D.z₁ ij.1
    (fun d ↦ ω (.inl d)) (fun d ↦ ω' (.inl d))
    (fun d hd ↦ h (.inl d) (by simpa [routeEncounterDraws, routeParentDraws, parentDrawSupport] using hd))
  have h₂ := D.second.localSupport_congr D.hb D.a₂ D.z₂ ij.2
    (fun d ↦ ω (.inr d)) (fun d ↦ ω' (.inr d))
    (fun d hd ↦ h (.inr d) (by simpa [routeEncounterDraws, routeParentDraws, parentDrawSupport] using hd))
  simp only [encounter, firstSupport, secondSupport, h₁, h₂]

theorem encounter_mean_le (ij : ParentPair m k) (h₀ : ij.1 ≠ 0) (hL : ij.1 ≠ Fin.last m) :
    (∑ ω : D.Sample, routeDrawMass ω * (D.encounter ij ω : ℝ)) ≤ 12279600 / (b : ℝ) := by
  classical
  let Q (x : D.first.Sample) (y : D.second.Sample) : ℝ :=
    routeEncounterCount (D.firstSupport ij.1 x) (D.secondSupport ij.2 y) (D.childNear ij)
  have hb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b from Nat.zero_lt_of_lt D.hb)
  have hMean (y : D.second.Sample) :
      (∑ x : D.first.Sample, routeDrawMass x * Q x y) ≤ 12279600 / (b : ℝ) := by
    have hVisit (c : Child b) := D.first.sample_interior_visit_le D.hb D.a₁ D.z₁ ij.1 h₀ hL c
    have hBound := routeEncounterCount_mean_le routeDrawMass (D.firstSupport ij.1)
      (D.secondSupport ij.2 y) (D.childNear ij) (B := 27) (δ := 1200 / (b : ℝ)^2)
      (by positivity) (fun q _ ↦ by exact_mod_cast D.childNear_card ij q)
      (fun c ↦ by simpa [firstSupport] using hVisit c)
    refine hBound.trans ?_
    have hCard : ((D.secondSupport ij.2 y).card : ℝ) ≤ 379 * (b : ℝ) := by
      exact_mod_cast D.secondSupport_card ij.2 y
    calc
      _ ≤ (379 * (b : ℝ)) * 27 * (1200 / (b : ℝ)^2) := by gcongr
      _ = _ := by field_simp; ring
  calc
    _ = ∑ x : D.first.Sample, ∑ y : D.second.Sample, routeDrawMass x * routeDrawMass y * Q x y :=
      routeDrawMass_sum_expect Q
    _ = ∑ y : D.second.Sample, routeDrawMass y * ∑ x : D.first.Sample, routeDrawMass x * Q x y := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl (fun x _ ↦ by ring)
    _ ≤ ∑ y : D.second.Sample, routeDrawMass y * (12279600 / (b : ℝ)) :=
      sum_le_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (hMean y) (routeDrawMass_nonneg y))
    _ = _ := by rw [← sum_mul, D.second.sum_sample_mass D.hb, one_mul]

end EncounterRefinement

end BoseEinstein.GoodSiteRouting
