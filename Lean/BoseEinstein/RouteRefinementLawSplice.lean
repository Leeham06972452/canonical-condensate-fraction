import BoseEinstein.RouteRefinementLawGeometry
import BoseEinstein.GoodSiteRoutingSplice

/-!
# The refined path of a route sample

Each sample produces a single simple fine path. Its support in each parent is
exactly that of the sampled local route, so the visit bound is a bound for the
refined path itself.
-/

namespace BoseEinstein.GoodSiteRouting.RefinementData

open SimpleGraph

variable {n b m : ℕ} (R : RefinementData n b m)

theorem exists_sampled_path (hb : 4 ≤ b) (a : R.waypointSet 0)
    (z : R.waypointSet (Fin.last m)) (ω : R.Sample) :
    ∃ p : (fineGrid n b).Path (R.parent 0, a.val) (R.parent (Fin.last m), z.val),
      (∀ i c, (R.parent i, c) ∈ p.val.support ↔ c ∈ R.localSupport hb a z i ω) ∧
      ∀ x ∈ p.val.support, ∃ i, x.1 = R.parent i := by
  let leg (i : Fin (m + 1)) := inParentPath (R.parent i) (R.localPath hb a z i ω)
  have hleg (i : Fin (m + 1)) (x) (hx : x ∈ (leg i).val.support) : x.1 = R.parent i :=
    ((mem_inParentPath_iff _ _ _).mp hx).1
  obtain ⟨p, hp, hs⟩ := exists_stitched_parent_paths R.parent R.injective_parent
    (fun i ↦ (R.entry a ω i).val) (fun i ↦ (R.exit z ω i).val) leg (R.sampled_cross a z ω) hleg
  have h : (∀ i c, (R.parent i, c) ∈ p.val.support ↔ c ∈ R.localSupport hb a z i ω) ∧
      ∀ x ∈ p.val.support, ∃ i, x.1 = R.parent i := by
    refine ⟨fun i c ↦ (hp i c).trans ?_, hs⟩
    simpa [leg, localSupport] using (mem_inParentPath_iff (R.parent i) (R.localPath hb a z i ω)
      (R.parent i, c))
  have ha : (R.parent 0, (R.entry a ω 0).val) = (R.parent 0, a.val) := by simp
  have hz : (R.parent (Fin.last m), (R.exit z ω (Fin.last m)).val) = (R.parent (Fin.last m), z.val) := by
    simp
  let q : (fineGrid n b).Path (R.parent 0, a.val) (R.parent (Fin.last m), z.val) :=
    ⟨p.val.copy ha hz, by simpa only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy] using p.property⟩
  refine ⟨q, ?_⟩
  simpa only [q, SimpleGraph.Walk.support_copy] using h

/-- The naturally sampled simple fine path along the parent sequence. -/
noncomputable def sampledPath (hb : 4 ≤ b) (a : R.waypointSet 0)
    (z : R.waypointSet (Fin.last m)) (ω : R.Sample) :
    (fineGrid n b).Path (R.parent 0, a.val) (R.parent (Fin.last m), z.val) :=
  (R.exists_sampled_path hb a z ω).choose

theorem mem_sampledPath_iff (hb : 4 ≤ b) (a : R.waypointSet 0) (z : R.waypointSet (Fin.last m))
    (ω : R.Sample) (i : Fin (m + 1)) (c : Child b) :
    (R.parent i, c) ∈ (R.sampledPath hb a z ω).val.support ↔ c ∈ R.localSupport hb a z i ω :=
  (R.exists_sampled_path hb a z ω).choose_spec.1 i c

theorem sampledPath_safe (hb : 4 ≤ b) (a : R.waypointSet 0) (z : R.waypointSet (Fin.last m))
    (ω : R.Sample) (x : Child n × Child b) (hx : x ∈ (R.sampledPath hb a z ω).val.support) :
    Safe (R.obstacle x.1) x.2 := by
  obtain ⟨i, hi⟩ := (R.exists_sampled_path hb a z ω).choose_spec.2 x hx
  rw [hi]
  exact R.local_path_safe hb a z i ω x.2 <|
    (R.mem_sampledPath_iff hb a z ω i x.2).mp (by simpa [← hi] using hx)

theorem sampledPath_visit_le (hb : 4 ≤ b) (a : R.waypointSet 0) (z : R.waypointSet (Fin.last m))
    (i : Fin (m + 1)) (e f : Fin m) (he : e.succ = i) (hf : f.castSucc = i) (c : Child b) :
    ∑ ω : R.Sample,
      (if (R.parent i, c) ∈ (R.sampledPath hb a z ω).val.support then routeDrawMass ω else 0) ≤
      1200 / (b : ℝ) ^ 2 := by
  classical
  simpa only [R.mem_sampledPath_iff] using R.sample_visit_le hb a z i e f he hf c

end BoseEinstein.GoodSiteRouting.RefinementData
