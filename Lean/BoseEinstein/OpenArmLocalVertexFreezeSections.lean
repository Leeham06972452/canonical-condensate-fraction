import BoseEinstein.OpenArmLocalVertexFreezeRules

/-! # Sections of the freezing law with vertices revealed by frozen owners -/

namespace BoseEinstein.OpenArmLocalVertexFreezeGeometry

open MeasureTheory Set OpenArmFreezeContext
open scoped Classical

noncomputable section

variable {Ω I B P V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
  [DecidableEq I] [DecidableEq P] [DecidableEq V] {L : SideLength}
  (G : OpenArmLocalVertexFreezeGeometry Ω I B P V L)

private abbrev Arm (B : Type*) := OpenArmPhysicalArm B

private def recorded (F : Finset I) (ends : I → Fin 2 → Torus L) (fill : Arm B)
    (z : FrozenArm F → Arm B) : OpenArmPhysicalFreezeRecord I B L := splitArmRecord F ends z (fun _ ↦ fill)

/-- The branch context reads the bath from its recorded trajectories. It
is independent of every surviving arm coordinate. -/
def recordedContext (ω : Ω) (F : Finset I) (ends : I → Fin 2 → Torus L) (fill : Arm B)
    (z : FrozenArm F → Arm B) := G.context ω (recorded F ends fill z)

/-- The dynamic freezing event is an exact rectangle in the surviving
coordinates once its actual frozen record is given. -/
theorem final_splitArmRecord_iff (ω : Ω) {S F : Finset I} (hFS : F ⊆ S)
    (ends : I → Fin 2 → Torus L) (fill : Arm B) (z : FrozenArm F → Arm B) (y : RemainingArm F → Arm B) :
    (G.rules ω).final S (splitArmRecord F ends z y) = F ↔
      let C := G.recordedContext ω F ends fill z
      z ∈ C.recordedSectionValid S F ends fill ∧ y ∈ univ.pi (C.recordedSectionArmAllowed S F ends fill z) := by
  let d := splitArmRecord F ends z y
  let d₀ := recorded F ends fill z
  let C := G.context ω d₀
  have hSame (i : I) (hi : i ∈ F) : d i = d₀ i := splitArmRecord_agrees_frozen F ends z _ _ i hi
  have hFinal : (G.rules ω).final F d = C.rules.final F d₀ :=
    ((G.rules ω).frozenAt_congr_records hSame F.card).trans (G.final_eq_context ω F d₀)
  have hPair (i j : I) : (G.rules ω).close i (d i) j (d j) ↔
      ∃ s t, C.markClose (ends i s) (ends j t) := Iff.rfl
  have hSep : C.EndsSeparated S F d₀ ends ↔ ∀ i ∈ S, i ∉ F → ∀ j ∈ S, j ≠ i →
      ¬ (G.rules ω).close i (d i) j (d j) := by
    have hEnd (i : I) (s : Fin 2) : (d₀ i s).2 = ends i s := rfl
    simp only [EndsSeparated, hEnd, ite_self, hPair, not_exists]
  have hLocal (i : I) : (∀ s, C.ArmPass F d₀ i s (d i s)) ↔
      ¬ (G.rules ω).initialBad i (d i) ∧ ¬ (G.rules ω).laterBad d F i (d i) := by
    have hInit : (G.rules ω).initialBad i (d i) ↔ ∃ s, C.initialArmBad (d i s) :=
      exists_congr fun s ↦ G.initialArmBad_iff ω G.baseline d₀ (d i s)
    rw [hInit, (G.rules ω).laterBad_congr hSame]
    simp only [ArmPass, rules, OpenArmFreezeContext.rules, not_exists, forall_and, C]
  have hAllowed (j : RemainingArm F) : y j ∈ C.recordedSectionArmAllowed S F ends fill z j ↔
      j.val.1 ∈ S → C.ArmPass F d₀ j.val.1 j.val.2 (d j.val.1 j.val.2) := by
    simp only [recordedSectionArmAllowed, mem_ofPred_eq, d, d₀, recorded, splitArmRecord, dite_eq_right j.property]
  change (G.rules ω).final S d = F ↔ _
  rw [(G.rules ω).final_eq_iff_final_on_frozen hFS, hFinal]
  change C.rules.final F d₀ = F ∧ (G.rules ω).SurvivorsPass S F d ↔
    (C.rules.final F d₀ = F ∧ C.EndsSeparated S F d₀ ends) ∧
      y ∈ univ.pi (C.recordedSectionArmAllowed S F ends fill z)
  rw [hSep]
  simp only [mem_univ_pi, hAllowed]
  constructor
  · rintro ⟨hF, hPass⟩
    refine ⟨⟨hF, fun i hi hNF ↦ (hPass i hi hNF).2.1⟩, fun j hj ↦ ?_⟩
    obtain ⟨hInitial, _, hLater⟩ := hPass j.val.1 hj j.property
    exact ((hLocal j.val.1).mpr ⟨hInitial, hLater⟩) j.val.2
  · rintro ⟨⟨hF, hDistance⟩, hTest⟩
    refine ⟨hF, fun i hi hNF ↦ ?_⟩
    obtain ⟨hInitial, hLater⟩ := (hLocal i).mp fun s ↦ hTest ⟨(i, s), hNF⟩ hi
    exact ⟨hInitial, hDistance i hi hNF, hLater⟩

theorem measurable_recorded (F : Finset I) (ends : Ω → I → Fin 2 → Torus L) (he : Measurable ends)
    (fill : Arm B) : Measurable (fun z : Ω × (FrozenArm F → Arm B) ↦ recorded F (ends z.1) fill z.2) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun s ↦ ?_
  have hEnd : Measurable (fun z : Ω × (FrozenArm F → Arm B) ↦ ends z.1 i s) :=
    (measurable_pi_apply s).comp ((measurable_pi_apply i).comp (he.comp measurable_fst))
  by_cases hi : i ∈ F
  · have hFrozen : Measurable (fun z : Ω × (FrozenArm F → Arm B) ↦ z.2 ⟨(i, s), hi⟩) :=
      (measurable_pi_apply (⟨(i, s), hi⟩ : FrozenArm F)).comp measurable_snd
    simpa only [recorded, splitArmRecord, dite_eq_left hi] using hFrozen.prodMk hEnd
  · simpa only [recorded, splitArmRecord, dite_eq_right hi] using
      ((measurable_const (a := fill)).prodMk hEnd)

variable [DiscreteMeasurableSpace B] [Fintype B] [Fintype P] [Fintype V]

theorem measurableSet_recordedSectionValid [Fintype I] (S F : Finset I)
    (ends : Ω → I → Fin 2 → Torus L) (he : Measurable ends) (fill : Arm B) :
    MeasurableSet {z : Ω × (FrozenArm F → Arm B) |
      z.2 ∈ (G.recordedContext z.1 F (ends z.1) fill z.2).recordedSectionValid S F (ends z.1) fill} := by
  let d (z : Ω × (FrozenArm F → Arm B)) := recorded F (ends z.1) fill z.2
  let obs (z : Ω × (FrozenArm F → Arm B)) := (z.1, d z)
  have hd : Measurable d := measurable_recorded F ends he fill
  have hObs : Measurable obs := measurable_fst.prodMk hd
  have hFinal := (G.sampled.observedTests obs hObs d hd).measurableSet_final_eq F F
  have hSep := G.sampled.measurableSet_endsSeparated_of obs (ends ∘ Prod.fst) (he.comp measurable_fst) d
    (fun _ _ _ ↦ rfl) S F
  change MeasurableSet {z | (G.sampled.context (obs z)).rules.final F (d z) = F ∧
    (G.sampled.context (obs z)).EndsSeparated S F (d z) ((ends ∘ Prod.fst) z)}
  exact hFinal.inter hSep

theorem measurableSet_recordedSectionArmAllowed (S F : Finset I)
    (ends : Ω → I → Fin 2 → Torus L) (he : Measurable ends) (fill : Arm B) (j : RemainingArm F) :
    MeasurableSet {p : (Ω × (FrozenArm F → Arm B)) × Arm B |
      p.2 ∈ (G.recordedContext p.1.1 F (ends p.1.1) fill p.1.2).recordedSectionArmAllowed
        S F (ends p.1.1) fill p.1.2 j} := by
  let Q := (Ω × (FrozenArm F → Arm B)) × Arm B
  by_cases hj : j.val.1 ∈ S
  · let d (p : Q) := recorded F (ends p.1.1) fill p.1.2
    let obs (p : Q) := (p.1.1, d p)
    let q (p : Q) := (p.2, ends p.1.1 j.val.1 j.val.2)
    have hd : Measurable d := (measurable_recorded F ends he fill).comp measurable_fst
    have hObs : Measurable obs := (measurable_fst.comp measurable_fst).prodMk hd
    have hEnd : Measurable (fun p : Q ↦ ends p.1.1 j.val.1 j.val.2) :=
      (measurable_pi_apply j.val.2).comp ((measurable_pi_apply j.val.1).comp
        (he.comp (measurable_fst.comp measurable_fst)))
    have hq : Measurable q := measurable_snd.prodMk hEnd
    change MeasurableSet {p : Q | j.val.1 ∈ S → (G.sampled.context (obs p)).ArmPass F (d p) j.val.1 j.val.2 (q p)}
    simp only [hj, true_implies]
    exact G.sampled.measurableSet_armPass_of obs hObs d hd q hq F j.val.1 j.val.2
  · simp only [recordedSectionArmAllowed, hj, false_implies, ofPred_true]
    exact MeasurableSet.univ

end
end BoseEinstein.OpenArmLocalVertexFreezeGeometry
