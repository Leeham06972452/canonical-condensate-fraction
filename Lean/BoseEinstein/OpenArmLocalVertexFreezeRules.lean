import BoseEinstein.OpenArmDynamicFreezeLaw

/-! # Freezing with vertices revealed by their frozen owners -/

namespace BoseEinstein

open MeasureTheory Set
open scoped Classical

noncomputable section

variable {Ω I B P V : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {L : SideLength}

/-- The vertex identifiers visible after freezing the indicated owners. -/
def openArmFrozenVertexIds [DecidableEq V] (layout : OpenArmPhysicalFreezeLayout I B P V L)
    (F : Finset I) (d : OpenArmPhysicalFreezeRecord I B L) : Finset V :=
  layout.exteriorVertices ∪ F.biUnion (fun i ↦ Finset.univ.biUnion
    (fun side ↦ layout.armVertices i side (d i side).1.1))

/-- The physical geometry can read a full sample, but each active bath
path and vertex use only the records already frozen. Original anchors are exposed. -/
structure OpenArmLocalVertexFreezeGeometry (Ω I B P V : Type*) [MeasurableSpace Ω] [MeasurableSpace B]
    [DecidableEq P] [DecidableEq V] (L : SideLength) where
  sampled : OpenArmSampledFreezeLayout (Ω × OpenArmPhysicalFreezeRecord I B L) I B P V L
  baseline : OpenArmPhysicalFreezeRecord I B L
  anchor_eq : ∀ ω d e v, v ∈ sampled.layout.originalAnchors →
    sampled.vertex (ω, d) v = sampled.vertex (ω, e) v
  vertex_eq : ∀ ω F d e, (∀ i ∈ F, d i = e i) →
    ∀ v ∈ openArmFrozenVertexIds sampled.layout F d,
      sampled.vertex (ω, d) v = sampled.vertex (ω, e) v
  path_eq : ∀ ω F d e, (∀ i ∈ F, d i = e i) → ∀ p ∈ openArmFrozenPieceIds sampled.layout F d,
    sampled.path (ω, d) p = sampled.path (ω, e) p

namespace OpenArmLocalVertexFreezeGeometry

variable [DecidableEq P] [DecidableEq V] (G : OpenArmLocalVertexFreezeGeometry Ω I B P V L)

/-- Physical freeze context evaluated using the observed sample. -/
def context (ω : Ω) (d : OpenArmPhysicalFreezeRecord I B L) := G.sampled.context (ω, d)

private abbrev Arm (B : Type*) (L : SideLength) := OpenArmPhysicalArm B × Torus L


theorem initialArmBad_iff (ω : Ω) (d e : OpenArmPhysicalFreezeRecord I B L) (q : Arm B L) :
    (G.context ω d).initialArmBad q ↔ (G.context ω e).initialArmBad q := by
  let A := G.sampled.layout.originalAnchors
  have hNeighbor (v : V) (hv : v ∈ A) :
      (G.context ω d).anchorNeighbor q.1 v ↔ (G.context ω e).anchorNeighbor q.1 v := by
    simp only [context, OpenArmSampledFreezeLayout.context, OpenArmPhysicalFreezeLayout.context,
      G.anchor_eq ω d e v hv]
  have hClose (v : V) (hv : v ∈ A) :
      (G.context ω d).anchorTooClose q.1 v ↔ (G.context ω e).anchorTooClose q.1 v := by
    simp only [context, OpenArmSampledFreezeLayout.context, OpenArmPhysicalFreezeLayout.context,
      G.anchor_eq ω d e v hv]
  have hCount : A.filter ((G.context ω d).anchorNeighbor q.1) =
      A.filter ((G.context ω e).anchorNeighbor q.1) := by
    ext v
    simp only [Finset.mem_filter]
    exact and_congr_right (hNeighbor v)
  unfold OpenArmFreezeContext.initialArmBad
  change _ ∨ _ ∨ _ ∨ _ < (A.filter _).card ∨ _ ↔ _ ∨ _ ∨ _ ∨ _ < (A.filter _).card ∨ _
  rw [hCount]
  exact or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl
    (or_congr Iff.rfl (exists_congr fun v ↦ and_congr_right (hClose v)))))


private theorem laterArmBad_iff_of_agree (ω : Ω) {d e : OpenArmPhysicalFreezeRecord I B L}
    {F : Finset I} (h : ∀ i ∈ F, d i = e i) (i : I) (s : Fin 2) (q : Arm B L) :
    (G.context ω d).laterArmBad (openArmFrozenPieceIds G.sampled.layout F d) (openArmFrozenVertexIds G.sampled.layout F d) i s q ↔
      (G.context ω e).laterArmBad (openArmFrozenPieceIds G.sampled.layout F d) (openArmFrozenVertexIds G.sampled.layout F d) i s q := by
  let pieces := openArmFrozenPieceIds G.sampled.layout F d
  have hVisit (p : P) (hp : p ∈ pieces) : (G.context ω d).visits q.1 p ↔ (G.context ω e).visits q.1 p := by
    simp only [context, OpenArmSampledFreezeLayout.context, OpenArmPhysicalFreezeLayout.context,
      G.path_eq ω F d e h p hp]
  have hReg (p : P) (hp : p ∈ pieces) : (G.context ω d).pieceIrregular p ↔ (G.context ω e).pieceIrregular p := by
    simp only [context, OpenArmSampledFreezeLayout.context, OpenArmPhysicalFreezeLayout.context,
      G.path_eq ω F d e h p hp]
  let vertices := openArmFrozenVertexIds G.sampled.layout F d
  have hVert (v : V) (hv : v ∈ vertices) : (G.context ω d).frozenVertexTooClose i s q v ↔
      (G.context ω e).frozenVertexTooClose i s q v := by
    simp only [context, OpenArmSampledFreezeLayout.context, OpenArmPhysicalFreezeLayout.context, G.vertex_eq ω F d e h v hv]
  have hCount : pieces.filter ((G.context ω d).visits q.1) = pieces.filter ((G.context ω e).visits q.1) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right (hVisit p)
  change (G.context ω d).laterArmBad pieces (openArmFrozenVertexIds G.sampled.layout F d) i s q ↔ (G.context ω e).laterArmBad pieces vertices i s q
  unfold OpenArmFreezeContext.laterArmBad
  rw [hCount]
  exact or_congr Iff.rfl (or_congr
    (exists_congr fun p ↦ and_congr_right fun hp ↦ and_congr (hVisit p hp) (hReg p hp))
    (exists_congr fun v ↦ and_congr_right (hVert v)))

theorem armPass_iff_of_agree (ω : Ω) {d e : OpenArmPhysicalFreezeRecord I B L}
    {F : Finset I} (h : ∀ i ∈ F, d i = e i) (i : I) (s : Fin 2) (q : Arm B L) :
    (G.context ω d).ArmPass F d i s q ↔ (G.context ω e).ArmPass F d i s q :=
  and_congr (not_congr (G.initialArmBad_iff ω d e q))
    (not_congr (G.laterArmBad_iff_of_agree ω h i s q))

/-- A single sample-wide freezing protocol. Later tests reconstruct their
bath from the preceding frozen records. -/
def rules (ω : Ω) : OpenArmFreezeRules I (OpenArmFreezeRecord (OpenArmPhysicalArm B) (Torus L)) where
  initialBad := (G.context ω G.baseline).rules.initialBad
  close := (G.context ω G.baseline).rules.close
  close_symm := (G.context ω G.baseline).rules.close_symm
  laterBad d := (G.context ω d).rules.laterBad d
  laterBad_congr := by
    intro d e F i q h
    rw [← (G.context ω e).rules.laterBad_congr h]
    change (∃ s, (G.context ω d).laterArmBad (openArmFrozenPieceIds G.sampled.layout F d)
      (openArmFrozenVertexIds G.sampled.layout F d) i s (q s)) ↔
      ∃ s, (G.context ω e).laterArmBad (openArmFrozenPieceIds G.sampled.layout F d)
        (openArmFrozenVertexIds G.sampled.layout F d) i s (q s)
    exact exists_congr fun s ↦ G.laterArmBad_iff_of_agree ω h i s (q s)
  laterBad_mono := fun {d} ↦ (G.context ω d).rules.laterBad_mono

variable [DecidableEq I]

theorem frozenAt_eq_context (ω : Ω) (S : Finset I) (d : OpenArmPhysicalFreezeRecord I B L) (n : ℕ) :
    (G.rules ω).frozenAt S d n = (G.context ω d).rules.frozenAt S d n := by
  induction n with
  | zero =>
      apply Finset.ext
      intro i
      change i ∈ (G.rules ω).initial S d ↔ i ∈ (G.context ω d).rules.initial S d
      simp only [OpenArmFreezeRules.mem_initial]
      exact and_congr_right fun _ ↦ or_congr
        (exists_congr fun s ↦ G.initialArmBad_iff ω G.baseline d (d i s)) Iff.rfl
  | succ n ih =>
      apply Finset.ext
      intro i
      change i ∈ (G.rules ω).step S d ((G.rules ω).frozenAt S d n) ↔
        i ∈ (G.context ω d).rules.step S d ((G.context ω d).rules.frozenAt S d n)
      rw [ih]
      simp only [OpenArmFreezeRules.mem_step]
      rfl

theorem final_eq_context (ω : Ω) (S : Finset I) (d : OpenArmPhysicalFreezeRecord I B L) :
    (G.rules ω).final S d = (G.context ω d).rules.final S d := G.frozenAt_eq_context ω S d _
omit [DecidableEq I] in
theorem observedTests [DiscreteMeasurableSpace B] [Fintype B] [Fintype P] [Fintype V]
    {Ξ : Type*} [MeasurableSpace Ξ] (obs : Ξ → Ω) (hObs : Measurable obs)
    (d : Ξ → OpenArmPhysicalFreezeRecord I B L) (hd : Measurable d) :
    OpenArmFreezeRules.ObservedTests (fun ξ ↦ G.rules (obs ξ)) d where
  initial i := G.sampled.measurableSet_initialBad_of (fun ξ ↦ (obs ξ, G.baseline))
    (hObs.prodMk measurable_const) _ ((measurable_pi_apply i).comp hd) i
  close i j := G.sampled.measurableSet_close_of (fun ξ ↦ (obs ξ, G.baseline)) _ _
    ((measurable_pi_apply i).comp hd) ((measurable_pi_apply j).comp hd) i j
  later F i := G.sampled.measurableSet_laterBad_of (fun ξ ↦ (obs ξ, d ξ)) (hObs.prodMk hd)
    d hd _ ((measurable_pi_apply i).comp hd) F i

end OpenArmLocalVertexFreezeGeometry
end
end BoseEinstein
