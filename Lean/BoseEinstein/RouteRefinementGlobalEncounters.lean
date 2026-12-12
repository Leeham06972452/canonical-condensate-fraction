import BoseEinstein.DeletionTransportTorusEncounterCounts
import BoseEinstein.RouteRefinementEncounterStep
import BoseEinstein.RouteRefinementLawSplice

/-! # The encounters of the stitched sampled paths -/

namespace BoseEinstein.GoodSiteRouting.EncounterRefinement

open Finset

noncomputable section

variable {n b m k : ℕ} (D : EncounterRefinement n b m k)

/-- The first sampled path after projecting its child coordinates to the finer torus. -/
def firstFineSites (ω : D.Sample) : Finset (Child (n * b)) :=
  ((D.first.sampledPath D.hb D.a₁ D.z₁ (fun d ↦ ω (.inl d))).val.support.toFinset).image finePoint

/-- The second sampled path after projecting its child coordinates to the finer torus. -/
def secondFineSites (ω : D.Sample) : Finset (Child (n * b)) :=
  ((D.second.sampledPath D.hb D.a₂ D.z₂ (fun d ↦ ω (.inr d))).val.support.toFinset).image finePoint

private theorem firstFineSites_has_parent (ω : D.Sample) {x : Child (n * b)}
    (hx : x ∈ D.firstFineSites ω) :
    ∃ i c, c ∈ D.firstSupport i (fun d ↦ ω (.inl d)) ∧ finePoint (D.first.parent i, c) = x := by
  obtain ⟨⟨a, c⟩, ha, rfl⟩ := mem_image.mp hx
  have hPath := List.mem_toFinset.mp ha
  obtain ⟨i, hi⟩ := (D.first.exists_sampled_path D.hb D.a₁ D.z₁ (fun d ↦ ω (.inl d))).choose_spec.2 _ hPath
  change a = D.first.parent i at hi
  subst a
  exact ⟨i, c, by simpa only [firstSupport, List.mem_toFinset] using
    (D.first.mem_sampledPath_iff D.hb D.a₁ D.z₁ _ i c).mp hPath, rfl⟩

private theorem secondFineSites_has_parent (ω : D.Sample) {y : Child (n * b)}
    (hy : y ∈ D.secondFineSites ω) :
    ∃ j c, c ∈ D.secondSupport j (fun d ↦ ω (.inr d)) ∧ finePoint (D.second.parent j, c) = y := by
  obtain ⟨⟨a, c⟩, ha, rfl⟩ := mem_image.mp hy
  have hPath := List.mem_toFinset.mp ha
  obtain ⟨j, hj⟩ := (D.second.exists_sampled_path D.hb D.a₂ D.z₂ (fun d ↦ ω (.inr d))).choose_spec.2 _ hPath
  change a = D.second.parent j at hj
  subst a
  exact ⟨j, c, by simpa only [secondSupport, List.mem_toFinset] using
    (D.second.mem_sampledPath_iff D.hb D.a₂ D.z₂ _ j c).mp hPath, rfl⟩

private def nearInParent (q : ℕ) (ij : ParentPair m k) (y : Child b) : Finset (Child b) := by
  classical
  exact univ.filter fun x ↦ PeriodicNear q (finePoint (D.second.parent ij.2, y))
    (finePoint (D.first.parent ij.1, x))

private def localCount (q : ℕ) (ij : ParentPair m k) (ω : D.Sample) : ℕ :=
  routeEncounterCount (D.firstSupport ij.1 (fun d ↦ ω (.inl d)))
    (D.secondSupport ij.2 (fun d ↦ ω (.inr d))) (D.nearInParent q ij)

private theorem globalEncounterCount_le_sum (q : ℕ) (hq : q < b) (ω : D.Sample) :
    routeEncounterCount (D.firstFineSites ω) (D.secondFineSites ω) (deletionTorusNearSites q) ≤
      ∑ ij ∈ D.parentPairs, D.localCount q ij ω := by
  classical
  let pairFinset (ij : ParentPair m k) := deletionRouteEncounterPairs
    (D.firstSupport ij.1 (fun d ↦ ω (.inl d)))
    (D.secondSupport ij.2 (fun d ↦ ω (.inr d))) (D.nearInParent q ij)
  let localPairs := D.parentPairs.sigma pairFinset
  let allPairs := deletionRouteEncounterPairs (D.firstFineSites ω) (D.secondFineSites ω) (deletionTorusNearSites q)
  let project (e : Σ ij : ParentPair m k, Σ _ : Child b, Child b) : Σ _ : Child (n * b), Child (n * b) :=
    ⟨finePoint (D.second.parent e.1.2, e.2.1), finePoint (D.first.parent e.1.1, e.2.2)⟩
  have hSurj : Set.SurjOn project (localPairs : Set _) allPairs := by
    rintro ⟨y, x⟩ hp
    obtain ⟨hy, hIn⟩ := mem_sigma.mp hp
    obtain ⟨hNear, hx⟩ := mem_inter.mp hIn
    obtain ⟨i, c, hc, rfl⟩ := D.firstFineSites_has_parent ω hx
    obtain ⟨j, d, hd, rfl⟩ := D.secondFineSites_has_parent ω hy
    have hNear' := (mem_deletionTorusNearSites q _ _).mp hNear
    refine ⟨⟨(i, j), ⟨d, c⟩⟩, ?_, rfl⟩
    apply mem_sigma.mpr
    refine ⟨(D.mem_parentPairs _).mpr (periodicNear_parent hq hNear').symm, mem_sigma.mpr ⟨hd, ?_⟩⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hNear'⟩, hc⟩
  rw [← deletionRouteEncounterPairs_card]
  exact (card_le_card_of_surjOn project hSurj).trans_eq (by
    simp only [localPairs, card_sigma, pairFinset, deletionRouteEncounterPairs_card, localCount])

private theorem localCount_le (q : ℕ) (ij : ParentPair m k) (ω : D.Sample) :
    D.localCount q ij ω ≤ 379 * b * (2 * q + 1) ^ 3 := by
  classical
  let V := D.secondSupport ij.2 (fun d ↦ ω (.inr d))
  have hNear (y : Child b) : (D.nearInParent q ij y).card ≤ (2 * q + 1) ^ 3 := by
    rw [← Set.ncard_coe_finset]
    have hSet : (D.nearInParent q ij y : Set (Child b)) =
        {x | PeriodicNear q (finePoint (D.second.parent ij.2, y)) (finePoint (D.first.parent ij.1, x))} := by
      ext x
      simp [nearInParent]
    rw [hSet]
    exact (periodicNear_in_parent_card q (D.first.parent ij.1) (finePoint (D.second.parent ij.2, y)))
  change (∑ y ∈ V, ((D.nearInParent q ij y) ∩ D.firstSupport ij.1 (fun d ↦ ω (.inl d))).card) ≤ _
  calc
    _ ≤ ∑ _y ∈ V, (2 * q + 1) ^ 3 := sum_le_sum fun y _ ↦ (card_le_card inter_subset_left).trans (hNear y)
    _ = V.card * (2 * q + 1) ^ 3 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (D.secondSupport_card ij.2 _)

/-- The neighboring parent indices count exactly the radius-one encounters
between the two simple parent paths. -/
theorem parentPairs_card_eq_encounterCount :
    D.parentPairs.card = routeEncounterCount (univ.image D.first.parent)
      (univ.image D.second.parent) (deletionTorusNearSites 1) := by
  classical
  rw [← deletionRouteEncounterPairs_card]
  refine card_bij (fun ij _ ↦ ⟨D.second.parent ij.2, D.first.parent ij.1⟩) ?_ ?_ ?_
  · intro ij hij
    have hNear := ((D.mem_parentPairs ij).mp hij).symm
    refine mem_sigma.mpr ⟨mem_image_of_mem _ (mem_univ _), mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact (mem_deletionTorusNearSites 1 _ _).2 hNear
    · exact mem_image_of_mem _ (mem_univ _)
  · intro ij _ ij' _ he
    exact Prod.ext (D.first.injective_parent (congrArg (fun e : Σ _ : Child n, Child n ↦ e.2) he))
      (D.second.injective_parent (congrArg Sigma.fst he))
  · rintro ⟨y, x⟩ hp
    obtain ⟨hy, hIn⟩ := mem_sigma.mp hp
    obtain ⟨hNear, hx⟩ := mem_inter.mp hIn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact ⟨(i, j), (D.mem_parentPairs _).2 ((mem_deletionTorusNearSites 1 _ _).1 hNear).symm, rfl⟩

/-- Fine encounters at radius `q < b` are bounded by the parent radius-one
encounters, with a linear factor in the branching base. -/
theorem fineEncounterCount_le_parentPairs (q : ℕ) (hq : q < b) (ω : D.Sample) :
    routeEncounterCount (D.firstFineSites ω) (D.secondFineSites ω) (deletionTorusNearSites q) ≤
      379 * b * (2 * q + 1) ^ 3 * D.parentPairs.card := by
  apply (D.globalEncounterCount_le_sum q hq ω).trans
  exact (sum_le_sum fun ij _ ↦ D.localCount_le q ij ω).trans_eq (by simp [Nat.mul_comm])

/-- Apply the one-level exponential estimate to the actual sampled paths. -/
theorem fineEncounter_exp_le {z : ℝ} (hz : 0 ≤ z)
    (hzB : (319 : ℝ) * z * (10233 * (b : ℝ)) ≤ 1) :
    (∑ ω : D.Sample, routeDrawMass ω * Real.exp (z *
      routeEncounterCount (D.firstFineSites ω) (D.secondFineSites ω) (deletionTorusNearSites 1))) ≤
      Real.exp (z * (54 * (10233 * (b : ℝ))) +
        Real.exp 1 * (12279600 / (b : ℝ)) * z * D.parentPairs.card) := by
  apply le_trans _ (D.encounter_sum_exp_le hz hzB)
  apply sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (routeDrawMass_nonneg ω)
  apply mul_le_mul_of_nonneg_left _ hz
  have hCount := D.globalEncounterCount_le_sum 1 (by have := D.hb; omega) ω
  change routeEncounterCount (D.firstFineSites ω) (D.secondFineSites ω) (deletionTorusNearSites 1) ≤
    ∑ ij ∈ D.parentPairs, D.encounter ij ω at hCount
  exact_mod_cast hCount

/-- At the last level the radius-30 encounter exponent is bounded by the
radius-one parent exponent with the manuscript's linear branching cost. -/
theorem fineEncounter30_exp_le (hb : 30 < b) {κ : ℝ} (hκ : 0 ≤ κ) :
    (∑ ω : D.Sample, routeDrawMass ω * Real.exp (κ *
      routeEncounterCount (D.firstFineSites ω) (D.secondFineSites ω) (deletionTorusNearSites 30))) ≤
      Real.exp ((κ * (379 * (b : ℝ) * 61 ^ 3)) * D.parentPairs.card) := by
  have (d : Index m k) : Nonempty (D.Draw d) := by
    cases d with
    | inl d => exact D.first.draw_nonempty D.hb d
    | inr d => exact D.second.draw_nonempty D.hb d
  calc
    _ ≤ ∑ ω : D.Sample, routeDrawMass ω *
        Real.exp ((κ * (379 * (b : ℝ) * 61 ^ 3)) * D.parentPairs.card) := by
      apply sum_le_sum
      intro ω _
      have hCount : (routeEncounterCount (D.firstFineSites ω) (D.secondFineSites ω)
          (deletionTorusNearSites 30) : ℝ) ≤ (379 * (b : ℝ) * 61 ^ 3) * D.parentPairs.card := by
        exact_mod_cast D.fineEncounterCount_le_parentPairs 30 hb ω
      apply mul_le_mul_of_nonneg_left _ (routeDrawMass_nonneg ω)
      rw [Real.exp_le_exp, mul_assoc]
      exact mul_le_mul_of_nonneg_left hCount hκ
    _ = _ := by rw [← sum_mul, sum_routeDrawMass, one_mul]

end
end BoseEinstein.GoodSiteRouting.EncounterRefinement
