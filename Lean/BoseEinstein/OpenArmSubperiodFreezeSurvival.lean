import BoseEinstein.OpenArmSubperiodFreezeGeometry
import BoseEinstein.OpenArmTorusInteractionGraph

/-! # Local witnesses against all rounds of subperiod freezing -/

namespace BoseEinstein.OpenArmSubperiodFreezeData

open MeasureTheory Set
open OAI.HardSphere.Bridge (leg mean)
open OAI.HardSphere.Wiener (Time)
open scoped Classical

noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] {L : SideLength}
  (D : OpenArmSubperiodFreezeData Ω I I L)

/-- A sample with the observed cut positions and all actual lifted arms. -/
abbrev FreezeSample (Ω I : Type*) (L : SideLength) := Ω × OpenArmPhysicalFreezeRecord I (I × Fin 2) L

def pinSample (p : FreezeSample Ω I L) (j : I × Fin 2) : OpenArmPinnedSample := (p.2 j.1 j.2).1.2

def armPath (p : FreezeSample Ω I L) (j : I × Fin 2) : C(Time, Fin 3 → ℝ) :=
  let a := pinSample p j
  leg D.duration a.1 a.2.1 a.2.2

/-- A genuine cut record agrees with the anchors and middle endpoints of
the observed sample, with one original assignment on each orientation. -/
structure RecordFits (assign : Fin 2 → Equiv.Perm I) (p : FreezeSample Ω I L) : Prop where
  assignment : ∀ i s, (p.2 i s).1.1 = (assign s i, s)
  anchor : ∀ i s, openArmPhysicalAnchor L (p.2 i s).1 = D.anchorPosition p.1 (assign s i, s)
  endpoint : ∀ i s, localTorusPositionProject L (pinSample p (i, s)).2.1 = (p.2 i s).2
  mark : ∀ i s, (p.2 i s).2 = D.markPosition p.1 i s
  pinned : ∀ j k, (pinSample p j).2.2 k 0 = 0 ∧ (pinSample p j).2.2 k 1 = 0

theorem armPath_zero {p : FreezeSample Ω I L} {assign : Fin 2 → Equiv.Perm I}
    (h : D.RecordFits assign p) (j : I × Fin 2) : D.armPath p j 0 = (pinSample p j).1 := by
  funext k
  change mean (pinSample p j).1 (pinSample p j).2.1 0 k +
    Real.sqrt (2 * D.duration) * (pinSample p j).2.2 k 0 = _
  simp [mean, (h.pinned j k).1]

theorem armPath_one {p : FreezeSample Ω I L} {assign : Fin 2 → Equiv.Perm I}
    (h : D.RecordFits assign p) (j : I × Fin 2) : D.armPath p j 1 = (pinSample p j).2.1 := by
  funext k
  change mean (pinSample p j).1 (pinSample p j).2.1 1 k +
    Real.sqrt (2 * D.duration) * (pinSample p j).2.2 k 1 = _
  simp [mean, (h.pinned j k).2]

/-- The full segment diameter test implies this bound on each constituent
arm's lift, regardless of the translations used to join the lifts. -/
def shortArmPair (p : FreezeSample Ω I L) (i : I) : Prop :=
  ∀ (s : Fin 2) (a b : Time), openArmLiftedNorm (D.armPath p (i, s) a - D.armPath p (i, s) b) ≤ D.r / 8

/-- The `200r` site test is on all physical arm pieces before freezing. -/
def pieceVisitsSite (p : FreezeSample Ω I L) (z : Torus L) (j : I × Fin 2) : Prop :=
  ∃ t ∈ Icc (0 : ℝ) D.duration, torusDistance L z
    (localTorusPositionProject L (D.armPath p j (openArmElapsedClock D.duration t))) < 200 * D.r

variable [Fintype I]

def siteVisitors (p : FreezeSample Ω I L) (z : Torus L) : Finset (I × Fin 2) :=
  Finset.univ.filter (D.pieceVisitsSite p z)

@[simp] theorem mem_siteVisitors (p : FreezeSample Ω I L) (z : Torus L) (j : I × Fin 2) :
    j ∈ D.siteVisitors p z ↔ D.pieceVisitsSite p z j := by simp [siteVisitors]

variable [DecidableEq I] [MeasurableSpace I]

omit [DecidableEq I] [MeasurableSpace I] in
private theorem visit_of_pin_near {p : FreezeSample Ω I L} {assign : Fin 2 → Equiv.Perm I}
    (hFits : D.RecordFits assign p) (ht : 0 < D.duration) {z : Torus L} {i : I} {s : Fin 2}
    (hNear : torusDistance L z (D.anchorPosition p.1 (assign s i, s)) < 200 * D.r) :
    (i, s) ∈ D.siteVisitors p z := by
  have hClock : openArmElapsedClock D.duration 0 = 0 := by
    apply Subtype.ext
    change ((openArmElapsedClock D.duration 0 : Time) : ℝ) = 0
    simpa only [zero_div] using (openArmElapsedClock_val (s := 0) ht ⟨le_rfl, ht.le⟩)
  apply (D.mem_siteVisitors p z (i, s)).mpr
  refine ⟨0, ⟨le_rfl, ht.le⟩, ?_⟩
  rw [hClock, D.armPath_zero hFits]
  change torusDistance L z (openArmPhysicalAnchor L (p.2 i s).1) < 200 * D.r
  rwa [hFits.anchor i s]

/-- A formal mark side is physically present only when it is used by
at least one arm. In a closed record both arms can share one mark ID. -/
def ActiveVertex : OpenArmSubperiodVertex I I → Prop
  | .inl _ => True
  | .inr (i, s) => ∃ side, D.markVertexSide i side = s

omit [MeasurableSpace I] in
theorem activeVertex_anchorId (a : I × Fin 2) : D.ActiveVertex (D.layout.anchorId a) := trivial

omit [MeasurableSpace I] in
theorem activeVertex_markId (i : I) (side : Fin 2) : D.ActiveVertex (D.layout.markId i side) :=
  ⟨side, rfl⟩

omit [MeasurableSpace I] in
theorem activeVertex_of_mem_originalAnchors {v : OpenArmSubperiodVertex I I}
    (hv : v ∈ D.layout.originalAnchors) : D.ActiveVertex v := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hv
  exact D.activeVertex_anchorId a

omit [MeasurableSpace I] in
theorem activeVertex_of_mem_frozenVertexIds {F : Finset I} {d : OpenArmPhysicalFreezeRecord I (I × Fin 2) L}
    {v : OpenArmSubperiodVertex I I} (hv : v ∈ D.layout.exteriorVertices ∪ F.biUnion (fun i ↦ Finset.univ.biUnion
      (fun side ↦ D.layout.armVertices i side (d i side).1.1))) : D.ActiveVertex v := by
  rcases Finset.mem_union.mp hv with h | h
  · exact D.activeVertex_of_mem_originalAnchors h
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨side, _, hside⟩ := Finset.mem_biUnion.mp hi
    change v ∈ {D.layout.anchorId (d i side).1.1, D.layout.markId i side} at hside
    rcases Finset.mem_insert.mp hside with h | h
    · exact h.symm ▸ D.activeVertex_anchorId (d i side).1.1
    · exact (Finset.mem_singleton.mp h).symm ▸ D.activeVertex_markId i side
/-- The cap and regularity tests are imposed on actual visitors, and the
separation test compares distinct observed vertices at the same phase. -/
structure SitePass (p : FreezeSample Ω I L) (z : Torus L) : Prop where
  visitorCap : (D.siteVisitors p z).card ≤ D.visitorCap
  anchorCap : (D.siteVisitors p z).card ≤ D.anchorCap
  regular : ∀ j ∈ D.siteVisitors p z, ¬ (D.sampledLayout.context p).pieceIrregular j
  separated : ∀ v w : OpenArmSubperiodVertex I I, D.ActiveVertex v → D.ActiveVertex w →
    v ≠ w → D.layout.vertexPhase v = D.layout.vertexPhase w →
    torusDistance L z (D.sampledLayout.vertex p v) < 200 * D.r →
    torusDistance L z (D.sampledLayout.vertex p w) < 200 * D.r →
    D.clearance < torusDistance L (D.sampledLayout.vertex p v) (D.sampledLayout.vertex p w)

private theorem anchorVertex_eq {p : FreezeSample Ω I L} {assign : Fin 2 → Equiv.Perm I}
    (hFits : D.RecordFits assign p) (i : I) (s : Fin 2) :
    D.sampledLayout.vertex p (D.layout.anchorId (p.2 i s).1.1) = openArmPhysicalAnchor L (p.2 i s).1 := by
  rw [hFits.assignment i s, hFits.anchor i s]
  rfl

private theorem markVertex_eq {p : FreezeSample Ω I L} {assign : Fin 2 → Equiv.Perm I}
    (hFits : D.RecordFits assign p) (i : I) (s : Fin 2) :
    D.sampledLayout.vertex p (D.layout.markId i s) = (p.2 i s).2 := by
  rw [hFits.mark i s]
  exact D.markPosition_eq_vertex p.1 i s

private theorem noClose_of_sitePass {p : FreezeSample Ω I L} {z : Torus L} (hGood : D.SitePass p z)
    (hr : 0 < D.r) (hs : D.clearance ≤ D.r) {v w : OpenArmSubperiodVertex I I}
    (hNear : torusDistance L z (D.sampledLayout.vertex p v) ≤ 2 * D.r)
    (hv : D.ActiveVertex v) (hw : D.ActiveVertex w)
    (hne : v ≠ w) (hPhase : D.layout.vertexPhase v = D.layout.vertexPhase w)
    (hClose : torusDistance L (D.sampledLayout.vertex p v) (D.sampledLayout.vertex p w) ≤ D.clearance) : False := by
  have hW := torusDistance_triangle L z (D.sampledLayout.vertex p v) (D.sampledLayout.vertex p w)
  exact (not_le_of_gt (hGood.separated v w hv hw hne hPhase
    (by linarith only [hNear, hr]) (by linarith only [hW, hNear, hClose, hs, hr]))) hClose

private theorem anchorCount_le_of_sitePass {p : FreezeSample Ω I L} {assign : Fin 2 → Equiv.Perm I}
    (hFits : D.RecordFits assign p) (ht : 0 < D.duration) {z : Torus L} (hGood : D.SitePass p z)
    (hr : 0 < D.r) (a : OpenArmPhysicalArm (I × Fin 2))
    (hNear : torusDistance L z (openArmPhysicalAnchor L a) ≤ 2 * D.r) :
    ((D.sampledLayout.context p).originalAnchors.filter ((D.sampledLayout.context p).anchorNeighbor a)).card
      ≤ D.anchorCap := by
  let owner : OpenArmSubperiodVertex I I → I × Fin 2 :=
    Sum.elim (fun b ↦ ((assign b.2).symm b.1, b.2)) id
  refine (Finset.card_le_card_of_injOn owner (t := D.siteVisitors p z) ?_ ?_).trans hGood.anchorCap
  · intro v hv
    obtain ⟨hvOrig, hvNear⟩ := Finset.mem_filter.mp hv
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hvOrig
    have hvDist : torusDistance L (openArmPhysicalAnchor L a) (D.anchorPosition p.1 b) ≤ 50 * D.r := hvNear.2
    have htDist := torusDistance_triangle L z (openArmPhysicalAnchor L a) (D.anchorPosition p.1 b)
    apply D.visit_of_pin_near hFits ht
    rw [(assign b.2).apply_symm_apply b.1]
    exact (show torusDistance L z (D.anchorPosition p.1 b) < 200 * D.r by
      linarith only [hNear, htDist, hvDist, hr])
  · intro v hv w hw he
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hv).1
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hw).1
    change ((assign a.2).symm a.1, a.2) = ((assign b.2).symm b.1, b.2) at he
    have hs := congrArg (fun j : I × Fin 2 ↦ j.2) he
    have hval := congrArg (fun j : I × Fin 2 ↦ j.1) he
    change a.2 = b.2 at hs
    change (assign a.2).symm a.1 = (assign b.2).symm b.1 at hval
    rw [← hs] at hval
    exact congrArg Sum.inl (Prod.ext ((assign a.2).symm.injective hval) hs)

/-- An eligible short mark at a passing site survives the actual dynamic
protocol. All possible bath pieces are screened, so no later round can
introduce a new conflict at this mark. -/
theorem not_mem_final_of_sitePass (baseline : OpenArmPhysicalFreezeRecord I (I × Fin 2) L)
    {p : FreezeSample Ω I L} {assign : Fin 2 → Equiv.Perm I} (hFits : D.RecordFits assign p)
    (ht : 0 < D.duration) (hr : 0 < D.r) (hs : D.clearance ≤ D.r)
    {z : Torus L} (hGood : D.SitePass p z) (S : Finset I) {i : I}
    (hLocal : ∀ s, torusDistance L z (p.2 i s).2 ≤ D.r) (hShort : D.shortArmPair p i) :
    i ∉ ((D.dynamicGeometry baseline).rules p.1).final S p.2 := by
  let C := D.sampledLayout.context p
  rw [(D.dynamicGeometry baseline).final_eq_context]
  change i ∉ C.rules.final S p.2
  have hConf (s : Fin 2) : (pinSample p (i, s)).2.2 ∈ openArmConfined D.duration
      (pinSample p (i, s)).1 (pinSample p (i, s)).2.1 (D.r / 8) := by
    intro t
    have h := hShort s t 0
    rwa [D.armPath_zero hFits] at h
  have hEnd (s : Fin 2) : torusDistance L (openArmPhysicalAnchor L (p.2 i s).1) (p.2 i s).2 ≤ D.r / 8 := by
    have h := torusDistance_projected_leg_le_of_confined L (hConf s) 1
    change torusDistance L (openArmPhysicalAnchor L (p.2 i s).1)
      (localTorusPositionProject L (D.armPath p (i, s) 1)) ≤ D.r / 8 at h
    rwa [D.armPath_one hFits, hFits.endpoint i s] at h
  have hAnchor (s : Fin 2) : torusDistance L z (openArmPhysicalAnchor L (p.2 i s).1) ≤ 2 * D.r := by
    have h := torusDistance_triangle L z (p.2 i s).2 (openArmPhysicalAnchor L (p.2 i s).1)
    rw [torusDistance_comm L (p.2 i s).2] at h
    linarith only [h, hEnd s, hLocal s, hr]
  have hOwn (s : Fin 2) : (i, s) ∈ D.siteVisitors p z := by
    apply D.visit_of_pin_near hFits ht
    rw [← hFits.anchor i s]
    linarith only [hAnchor s, hr]
  have hNoAnchor (s : Fin 2) (v : OpenArmSubperiodVertex I I) (hv : D.ActiveVertex v) :
      ¬ C.anchorTooClose (p.2 i s).1 v := by
    rintro ⟨⟨hne, hphase⟩, hClose⟩
    refine D.noClose_of_sitePass hGood hr hs
      (v := D.layout.anchorId (p.2 i s).1.1) (w := v)
      ?_ (D.activeVertex_anchorId _) hv hne hphase ?_
    · rw [D.anchorVertex_eq hFits i s]
      exact hAnchor s
    · rw [D.anchorVertex_eq hFits i s]
      exact hClose
  have hNoMark (s : Fin 2) (v : OpenArmSubperiodVertex I I) (hv : D.ActiveVertex v)
      (hne : D.layout.markId i s ≠ v) (hphase : D.layout.markPhase = D.layout.vertexPhase v) :
      ¬ torusDistance L (p.2 i s).2 (D.sampledLayout.vertex p v) ≤ D.clearance := by
    intro hClose
    refine D.noClose_of_sitePass hGood hr hs
      (v := D.layout.markId i s) (w := v) ?_ (D.activeVertex_markId i s) hv hne hphase ?_
    · rw [D.markVertex_eq hFits i s]
      linarith only [hLocal s, hr]
    · rw [D.markVertex_eq hFits i s]
      exact hClose
  apply C.not_mem_final_of_armPass S p.2
  · intro s
    refine ⟨?_, ?_⟩
    · rintro (hIrreg | hUnconf | hFar | hCount | ⟨v, hv, hClose⟩)
      · apply hGood.regular (i, s) (hOwn s)
        intro hReg
        apply hIrreg
        intro J hJ
        have h := Finset.mem_singleton.mp (show J ∈ ({Icc (0 : ℝ) D.duration} : Finset (Set ℝ)) from hJ)
        subst J
        exact hReg
      · apply hUnconf
        intro q
        exact (hConf s q).trans (show D.r / 8 ≤ 10 * D.r by linarith only [hr])
      · change 6 * D.r < torusDistance L (openArmPhysicalAnchor L (p.2 i s).1) (p.2 i s).2 at hFar
        linarith only [hFar, hEnd s, hr]
      · exact (not_lt_of_ge (D.anchorCount_le_of_sitePass hFits ht hGood hr _ (hAnchor s))) hCount
      · exact hNoAnchor s v (D.activeVertex_of_mem_originalAnchors hv) hClose
    · let pieces := openArmFrozenPieceIds D.layout (S.erase i) p.2
      have hSub : pieces.filter (C.visits (p.2 i s).1) ⊆ D.siteVisitors p z := by
        intro j hj
        obtain ⟨_, q, hq, hDist⟩ := Finset.mem_filter.mp hj
        apply (D.mem_siteVisitors ..).mpr
        refine ⟨q, hq, ?_⟩
        let w := localTorusPositionProject L (D.armPath p j (openArmElapsedClock D.duration q))
        have hTri := torusDistance_triangle L z (openArmPhysicalAnchor L (p.2 i s).1) w
        change torusDistance L (openArmPhysicalAnchor L (p.2 i s).1) w < 12 * D.r at hDist
        change torusDistance L z w < 200 * D.r
        linarith only [hTri, hAnchor s, hDist, hr]
      rintro (hCount | ⟨j, hj, hVisit, hIrreg⟩ | ⟨v, hv, hClose⟩)
      · exact (not_lt_of_ge ((Finset.card_le_card hSub).trans hGood.visitorCap)) hCount
      · exact hGood.regular j (hSub (Finset.mem_filter.mpr ⟨hj, hVisit⟩)) hIrreg
      · rcases hClose with hClose | ⟨⟨hne, hPhase⟩, hDist⟩
        · exact hNoAnchor s v (D.activeVertex_of_mem_frozenVertexIds hv) hClose
        · exact hNoMark s v (D.activeVertex_of_mem_frozenVertexIds hv) hne hPhase hDist
  · intro j _ hji s t hClose
    refine hNoMark s (D.layout.markId j t) (D.activeVertex_markId j t) ?_ rfl ?_
    · intro he
      exact hji (congrArg Prod.fst (Sum.inr.inj he)).symm
    · rw [D.markVertex_eq hFits j t]
      exact hClose

end
end BoseEinstein.OpenArmSubperiodFreezeData



