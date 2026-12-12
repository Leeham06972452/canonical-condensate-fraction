import BoseEinstein.OpenArmSampledFreezeTests
import BoseEinstein.OpenArmFreezeRecordedSection

/-! # Measurable recorded sections of a sampled physical freezing history -/

namespace BoseEinstein.OpenArmSampledFreezeLayout

open MeasureTheory Set OpenArmFreezeContext
open scoped Classical

noncomputable section

variable {Ω I B P V : Type*} [MeasurableSpace Ω] {L : SideLength}
  (H : OpenArmSampledFreezeLayout Ω I B P V L)
  {Ξ : Type*} [MeasurableSpace Ξ]

private abbrev Record (B : Type*) (L : SideLength) := OpenArmFreezeRecord (OpenArmPhysicalArm B) (Torus L)

variable [DecidableEq I] [DecidableEq P] [DecidableEq V]

omit [DecidableEq P] [DecidableEq V] in
/-- The endpoint lists determine all the separation tests in a recorded
section, including comparisons against the endpoints of frozen marks. -/
theorem measurableSet_endsSeparated_of [Fintype I]
    (obs : Ξ → Ω) (ends : Ξ → I → Fin 2 → Torus L) (he : Measurable ends)
    (d : Ξ → I → Record B L) (hd : ∀ ξ i s, (d ξ i s).2 = ends ξ i s) (S F : Finset I) :
    MeasurableSet {ξ | (H.context (obs ξ)).EndsSeparated S F (d ξ) (ends ξ)} := by
  simp only [OpenArmFreezeContext.EndsSeparated, hd, ite_self, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun t ↦ ?_
  exact (H.measurableSet_markClose_of obs _ _
    ((measurable_pi_apply s).comp ((measurable_pi_apply i).comp he))
    ((measurable_pi_apply t).comp ((measurable_pi_apply j).comp he))).compl

variable [MeasurableSpace B] [DiscreteMeasurableSpace B] [Fintype B] [Fintype P] [Fintype V]

omit [DecidableEq I] in
/-- These jointly measurable tests feed the observable freezing-history
recursion, with no measurability requirement on the space of layouts. -/
theorem observedTests (obs : Ξ → Ω) (hObs : Measurable obs)
    (d : Ξ → I → Record B L) (hd : Measurable d) :
    OpenArmFreezeRules.ObservedTests (fun ξ ↦ (H.context (obs ξ)).rules) d where
  initial i := H.measurableSet_initialBad_of obs hObs _ ((measurable_pi_apply i).comp hd) i
  close i j := H.measurableSet_close_of obs _ _ ((measurable_pi_apply i).comp hd)
    ((measurable_pi_apply j).comp hd) i j
  later F i := H.measurableSet_laterBad_of obs hObs d hd _ ((measurable_pi_apply i).comp hd) F i

private def sectionRecord (F : Finset I) (ends : Ω → I → Fin 2 → Torus L) (fill : OpenArmPhysicalArm B)
    (z : Ω × (FrozenArm F → OpenArmPhysicalArm B)) : I → Record B L :=
  splitArmRecord F (ends z.1) z.2 (fun _ ↦ fill)

omit [DiscreteMeasurableSpace B] [Fintype B] [Fintype P] [Fintype V] in
private theorem measurable_sectionRecord (F : Finset I) (ends : Ω → I → Fin 2 → Torus L)
    (he : Measurable ends) (fill : OpenArmPhysicalArm B) : Measurable (sectionRecord F ends fill) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun s ↦ ?_
  have hEnd : Measurable (fun z : Ω × (FrozenArm F → OpenArmPhysicalArm B) ↦ ends z.1 i s) :=
    (measurable_pi_apply s).comp ((measurable_pi_apply i).comp (he.comp measurable_fst))
  by_cases hi : i ∈ F
  · have hFrozen : Measurable (fun z : Ω × (FrozenArm F → OpenArmPhysicalArm B) ↦ z.2 ⟨(i, s), hi⟩) :=
      (measurable_pi_apply (⟨(i, s), hi⟩ : FrozenArm F)).comp measurable_snd
    simpa only [sectionRecord, splitArmRecord, dite_eq_left hi] using hFrozen.prodMk hEnd
  · simpa only [sectionRecord, splitArmRecord, dite_eq_right hi] using
      ((measurable_const (a := fill)).prodMk hEnd)

/-- Joint measurability of the validity condition in the disintegration
theorem for the physical freezing law. -/
theorem measurableSet_recordedSectionValid [Fintype I] (S F : Finset I)
    (ends : Ω → I → Fin 2 → Torus L) (he : Measurable ends) (fill : OpenArmPhysicalArm B) :
    MeasurableSet {z : Ω × (FrozenArm F → OpenArmPhysicalArm B) |
      z.2 ∈ (H.context z.1).recordedSectionValid S F (ends z.1) fill} := by
  let d := sectionRecord F ends fill
  have hFinal := (H.observedTests Prod.fst measurable_fst d (measurable_sectionRecord F ends he fill)).measurableSet_final_eq F F
  have hSep := H.measurableSet_endsSeparated_of Prod.fst (ends ∘ Prod.fst) (he.comp measurable_fst) d
    (fun _ _ _ ↦ rfl) S F
  change MeasurableSet {z | (H.context z.1).rules.final F (d z) = F ∧
    (H.context z.1).EndsSeparated S F (d z) ((ends ∘ Prod.fst) z)}
  exact hFinal.inter hSep

/-- Joint measurability of the admissible surviving-arm section. The passed
tests read the moving bath and the paths of the recorded frozen labels. -/
theorem measurableSet_recordedSectionArmAllowed (S F : Finset I)
    (ends : Ω → I → Fin 2 → Torus L) (he : Measurable ends) (fill : OpenArmPhysicalArm B)
    (j : RemainingArm F) :
    MeasurableSet {p : (Ω × (FrozenArm F → OpenArmPhysicalArm B)) × OpenArmPhysicalArm B |
      p.2 ∈ (H.context p.1.1).recordedSectionArmAllowed S F (ends p.1.1) fill p.1.2 j} := by
  let Q := (Ω × (FrozenArm F → OpenArmPhysicalArm B)) × OpenArmPhysicalArm B
  by_cases hj : j.val.1 ∈ S
  · let q (p : Q) := (p.2, ends p.1.1 j.val.1 j.val.2)
    have hEnd : Measurable (fun p : Q ↦ ends p.1.1 j.val.1 j.val.2) :=
      (measurable_pi_apply j.val.2).comp ((measurable_pi_apply j.val.1).comp
        (he.comp (measurable_fst.comp measurable_fst)))
    have hq : Measurable q := measurable_snd.prodMk hEnd
    change MeasurableSet {p : Q | j.val.1 ∈ S → (H.context p.1.1).ArmPass F
      ((sectionRecord F ends fill ∘ Prod.fst) p) j.val.1 j.val.2 (q p)}
    simp only [hj, true_implies]
    exact H.measurableSet_armPass_of (fun p : Q ↦ p.1.1) (measurable_fst.comp measurable_fst)
      (sectionRecord F ends fill ∘ Prod.fst) ((measurable_sectionRecord F ends he fill).comp measurable_fst)
      q hq F j.val.1 j.val.2
  · simp only [recordedSectionArmAllowed, hj, false_implies, ofPred_true]
    exact MeasurableSet.univ

end
end BoseEinstein.OpenArmSampledFreezeLayout
