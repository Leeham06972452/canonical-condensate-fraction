import Mathlib

/-!
# Exact splicing of local routes

Paths in disjoint parent fibers can be concatenated across their designated
portals. The resulting path visits exactly the vertices in the chosen local
paths, so a visit in a fixed parent depends on that parent's local choices.
-/

namespace BoseEinstein.GoodSiteRouting

open SimpleGraph

variable {V : Type*} {F : SimpleGraph V}

private theorem isPath_append_of_support_intersection {u x v : V}
    (p : F.Walk u x) (q : F.Walk x v) (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ c ∈ p.support, c ∈ q.support → c = x) : (p.append q).IsPath := by
  induction p with
  | nil => exact hq
  | @cons a b x h p ih =>
    obtain ⟨hp, ha⟩ := (SimpleGraph.Walk.cons_isPath_iff h p).mp hp
    change (SimpleGraph.Walk.cons h (p.append q)).IsPath
    refine (SimpleGraph.Walk.cons_isPath_iff h (p.append q)).mpr ⟨?_, ?_⟩
    · exact ih q hp hq (fun c hc hcq ↦ hinter c (by simp [hc]) hcq)
    · intro ha'
      rcases (SimpleGraph.Walk.mem_support_append_iff p q).mp ha' with hl | hr
      · exact ha hl
      · have he := hinter a (by simp) hr
        exact ha (by rw [he]; exact p.end_mem_support)

/-- Splicing through a portal between two disjoint supports introduces no
visits besides the vertices of the chosen paths. -/
theorem exists_splice_paths {u x y v : V} (p : F.Path u x) (q : F.Path y v) (hxy : F.Adj x y)
    (hdisj : ∀ c ∈ p.val.support, c ∉ q.val.support) :
    ∃ walk : F.Path u v, ∀ c, c ∈ walk.val.support ↔ c ∈ p.val.support ∨ c ∈ q.val.support := by
  let bridge := SimpleGraph.Walk.cons hxy q.val
  have hbridge : bridge.IsPath := (SimpleGraph.Walk.cons_isPath_iff hxy _).mpr
    ⟨q.property, hdisj x p.val.end_mem_support⟩
  have hmem (c : V) : c ∈ bridge.support ↔ c = x ∨ c ∈ q.val.support := by
    change c ∈ x :: q.val.support ↔ _
    exact List.mem_cons
  have hpath := isPath_append_of_support_intersection p.val bridge p.property hbridge (by
    intro c hc hc'
    rcases (hmem c).mp hc' with he | hr
    · exact he
    · exact (hdisj c hc hr).elim)
  refine ⟨⟨p.val.append bridge, hpath⟩, fun c ↦ ?_⟩
  change c ∈ (p.val.append bridge).support ↔ _
  rw [SimpleGraph.Walk.mem_support_append_iff p.val bridge, hmem]
  constructor
  · rintro (hp | rfl | hq)
    · exact Or.inl hp
    · exact Or.inl p.val.end_mem_support
    · exact Or.inr hq
  · rintro (hp | hq)
    · exact Or.inl hp
    · exact Or.inr (Or.inr hq)

/-- Stitch `m+1` paths across their `m` portals, retaining the exact support
of the chosen local routes. -/
theorem exists_stitched_paths {m : ℕ} (start stop : Fin (m + 1) → V)
    (leg : ∀ i, F.Path (start i) (stop i))
    (portal : ∀ i : Fin m, F.Adj (stop i.castSucc) (start i.succ))
    (hdisj : ∀ i j, i ≠ j → ∀ c ∈ (leg i).val.support, c ∉ (leg j).val.support) :
    ∃ path : F.Path (start 0) (stop (Fin.last m)),
      ∀ c, c ∈ path.val.support ↔ ∃ i, c ∈ (leg i).val.support := by
  induction m with
  | zero =>
    refine ⟨leg 0, fun c ↦ ⟨fun hc ↦ ⟨0, hc⟩, ?_⟩⟩
    rintro ⟨i, hi⟩
    have h : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact hi
  | succ m ih =>
    have htPortal (i : Fin m) : F.Adj (stop i.castSucc.succ) (start i.succ.succ) := portal i.succ
    have htDisj (i j : Fin (m + 1)) (hij : i ≠ j) :
        ∀ c ∈ (leg i.succ).val.support, c ∉ (leg j.succ).val.support :=
      hdisj i.succ j.succ (fun h ↦ hij (Fin.succ_inj.mp h))
    obtain ⟨tail, htail⟩ := ih (fun i ↦ start i.succ) (fun i ↦ stop i.succ)
      (fun i ↦ leg i.succ) htPortal htDisj
    have hhead : ∀ c ∈ (leg 0).val.support, c ∉ tail.val.support := by
      intro c hc ht
      obtain ⟨i, hi⟩ := (htail c).mp ht
      exact hdisj 0 i.succ (Fin.succ_ne_zero i).symm c hc hi
    obtain ⟨path, hpath⟩ := exists_splice_paths (leg 0) tail (portal 0) hhead
    refine ⟨path, fun c ↦ ?_⟩
    rw [hpath, htail]
    constructor
    · rintro (hc | ⟨i, hc⟩)
      · exact ⟨0, hc⟩
      · exact ⟨i.succ, hc⟩
    · rintro ⟨i, hi⟩
      exact Fin.cases (fun h ↦ Or.inl h) (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi

/-- The support of the stitched path in a prescribed parent is exactly the
support of that parent's chosen leg. Only the listed parents are visited. -/
theorem exists_stitched_parent_paths {P C : Type*} {G : SimpleGraph (P × C)} {m : ℕ}
    (parent : Fin (m + 1) → P) (hp : Function.Injective parent)
    (entry exit : Fin (m + 1) → C) (leg : ∀ i, G.Path (parent i, entry i) (parent i, exit i))
    (portal : ∀ i : Fin m, G.Adj (parent i.castSucc, exit i.castSucc) (parent i.succ, entry i.succ))
    (hleg : ∀ i, ∀ c ∈ (leg i).val.support, c.1 = parent i) :
    ∃ path : G.Path (parent 0, entry 0) (parent (Fin.last m), exit (Fin.last m)),
      (∀ i (c : C), (parent i, c) ∈ path.val.support ↔ (parent i, c) ∈ (leg i).val.support) ∧
      ∀ c ∈ path.val.support, ∃ i, c.1 = parent i := by
  have hd : ∀ i j, i ≠ j → ∀ c ∈ (leg i).val.support, c ∉ (leg j).val.support := by
    intro i j hij c hci hcj
    exact hij (hp ((hleg i c hci).symm.trans (hleg j c hcj)))
  obtain ⟨path, hs⟩ := exists_stitched_paths (fun i ↦ (parent i, entry i)) (fun i ↦ (parent i, exit i))
    leg portal hd
  refine ⟨path, fun i c ↦ ⟨?_, fun h ↦ (hs _).mpr ⟨i, h⟩⟩, fun c hc ↦ ?_⟩
  · intro hc
    obtain ⟨j, hj⟩ := (hs _).mp hc
    have he : i = j := hp (hleg j (parent i, c) hj)
    exact he ▸ hj
  · obtain ⟨i, hi⟩ := (hs _).mp hc
    exact ⟨i, hleg i c hi⟩

end BoseEinstein.GoodSiteRouting
