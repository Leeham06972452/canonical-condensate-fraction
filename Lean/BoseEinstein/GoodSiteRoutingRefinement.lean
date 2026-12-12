import BoseEinstein.GoodSiteRoutingPortals

/-!
# Refining a simple parent path

Each parent contributes a bounded safe route. A designated crossing connects
consecutive routes, and the parent support controls the number of children
in each parent after concatenation.
-/

namespace BoseEinstein.GoodSiteRouting

open SimpleGraph

variable {b : ℕ} {P : Type*}

private theorem support_card_le {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    {c | c ∈ p.support}.ncard ≤ p.length + 1 := by
  classical
  have hs : {c | c ∈ p.support} = (p.support.toFinset : Set V) := by ext c; simp
  rw [hs, Set.ncard_coe_finset, ← SimpleGraph.Walk.length_support]
  exact List.toFinset_card_le _

private theorem exists_local_walk (F : SimpleGraph (P × Child b))
    (hGrid : ∀ p {u v}, (grid b).Adj u v → F.Adj (p, u) (p, v))
    (O : P → Option (Obstacle b)) (hb : 3 ≤ b) (p : P) {u v w : Child b}
    (hu : Safe (O p) u) (hv : Safe (O p) v) (hw : Safe (O p) w) :
    ∃ r : F.Walk (p, u) (p, v), r.length ≤ 378 * b ∧
      ∀ c ∈ r.support, c.1 = p ∧ Safe (O p) c.2 := by
  obtain ⟨r, hr, hrS⟩ := exists_safe_path (O p) hb hu hv hw (Equiv.refl _) (Equiv.refl _)
  let f : (grid b) →g F := ⟨fun c ↦ (p, c), fun h ↦ hGrid p h⟩
  refine ⟨(r : (grid b).Walk u v).map f, by simpa using hr, ?_⟩
  intro c hc
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  exact ⟨rfl, (hrS d hd).1⟩

variable [Fintype P]

/-- Adjacent parents supply safe portals, and each local grid edge remains a
fine edge. These data refine a simple parent path to a simple child path, with
at most `378 * b + 1` vertices in each parent. -/
theorem exists_refined_path (G : SimpleGraph P) (F : SimpleGraph (P × Child b))
    (hb : 3 ≤ b) (O : P → Option (Obstacle b))
    (hGrid : ∀ p {u v}, (grid b).Adj u v → F.Adj (p, u) (p, v))
    (hCross : ∀ {p q}, G.Adj p q →
      ∃ u v, Safe (O p) u ∧ Safe (O q) v ∧ F.Adj (p, u) (q, v))
    (w : P → Child b) (hw : ∀ p, Safe (O p) (w p))
    {p q : P} (r : G.Walk p q) (hr : r.IsPath) {a z : Child b}
    (ha : Safe (O p) a) (hz : Safe (O q) z) :
    ∃ t : F.Path (p, a) (q, z),
      (∀ c ∈ (t : F.Walk (p, a) (q, z)).support, c.1 ∈ r.support ∧ Safe (O c.1) c.2) ∧
      ∀ y : P, {c | c ∈ (t : F.Walk (p, a) (q, z)).support ∧ c.1 = y}.ncard ≤ 378 * b + 1 := by
  classical
  have hlift {i j : P} (s : G.Walk i j) (hs : s.IsPath) {u v : Child b}
      (hu : Safe (O i) u) (hv : Safe (O j) v) :
      ∃ t : F.Walk (i, u) (j, v),
        (∀ c ∈ t.support, c.1 ∈ s.support ∧ Safe (O c.1) c.2) ∧
        ∀ y : P, {c | c ∈ t.support ∧ c.1 = y}.ncard ≤ 378 * b + 1 := by
    induction s generalizing u with
    | @nil i =>
      obtain ⟨t, ht, htS⟩ := exists_local_walk F hGrid O hb i hu hv (hw i)
      refine ⟨t, fun c hc ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨he, hs⟩ := htS c hc
        exact ⟨by simp [he], by simpa [he] using hs⟩
      · exact (Set.ncard_le_ncard (fun _ hc ↦ hc.1)).trans
          ((support_card_le t).trans (Nat.add_le_add_right ht 1))
    | @cons i j k h s ih =>
      obtain ⟨hs, hi⟩ := (SimpleGraph.Walk.cons_isPath_iff h s).mp hs
      obtain ⟨x, y, hx, hy, hxy⟩ := hCross h
      obtain ⟨l, hl, hlS⟩ := exists_local_walk F hGrid O hb i hu hx (hw i)
      obtain ⟨t, htS, htN⟩ := ih hs hy hv
      let bridge := SimpleGraph.Walk.cons hxy t
      let total := l.append bridge
      have htotal {c : P × Child b} (hc : c ∈ total.support) : c ∈ l.support ∨ c ∈ t.support := by
        rcases (SimpleGraph.Walk.mem_support_append_iff l bridge).mp hc with hc | hc
        · exact Or.inl hc
        · change c ∈ (i, x) :: t.support at hc
          rcases List.mem_cons.mp hc with he | hc
          · exact Or.inl (he ▸ l.end_mem_support)
          · exact Or.inr hc
      refine ⟨total, fun c hc ↦ ?_, fun m ↦ ?_⟩
      · rcases htotal hc with hc | hc
        · obtain ⟨he, hs⟩ := hlS c hc
          exact ⟨by simp [he], by simpa [he] using hs⟩
        · obtain ⟨hp, hs⟩ := htS c hc
          exact ⟨by simp [hp], hs⟩
      · by_cases hm : m = i
        · have hsub : {c | c ∈ total.support ∧ c.1 = m} ⊆ {c | c ∈ l.support} := by
            rintro c ⟨hc, hcm⟩
            rcases htotal hc with hlc | htc
            · exact hlc
            · exact (hi ((hcm.trans hm) ▸ (htS c htc).1)).elim
          exact (Set.ncard_le_ncard hsub).trans ((support_card_le l).trans (Nat.add_le_add_right hl 1))
        · have hsub : {c | c ∈ total.support ∧ c.1 = m} ⊆ {c | c ∈ t.support ∧ c.1 = m} := by
            rintro c ⟨hc, hcm⟩
            rcases htotal hc with hlc | htc
            · exact (hm (hcm.symm.trans (hlS c hlc).1)).elim
            · exact ⟨htc, hcm⟩
          exact (Set.ncard_le_ncard hsub).trans (htN m)
  obtain ⟨t, htS, htN⟩ := hlift r hr ha hz
  refine ⟨t.toPath, fun c hc ↦ htS c (t.support_toPath_subset_support hc), fun y ↦ ?_⟩
  have hsub : {c | c ∈ (t.toPath : F.Walk (p, a) (q, z)).support ∧ c.1 = y} ⊆
      {c | c ∈ t.support ∧ c.1 = y} :=
    fun _ hc ↦ ⟨t.support_toPath_subset_support hc.1, hc.2⟩
  exact (Set.ncard_le_ncard hsub).trans (htN y)

end BoseEinstein.GoodSiteRouting
