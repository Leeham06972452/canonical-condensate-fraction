import BoseEinstein.OpenArmFreezeRecordedSection
import BoseEinstein.OpenArmConditionalGibbs
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! # The joint law of the frozen record and the remaining arms -/

namespace BoseEinstein.OpenArmFreezeContext

open Classical Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {I A X P V : Type*} [Fintype I] [DecidableEq I] [DecidableEq P] [DecidableEq V]
  [MeasurableSpace A] (C : OpenArmFreezeContext I A X P V)

theorem measurableSet_recordedSectionValid [MeasurableSpace X] (h : C.rules.MeasurableTests) (S F : Finset I)
    (ends : I → Fin 2 → X) (fill : A) : MeasurableSet (C.recordedSectionValid S F ends fill) := by
  let r (z : FrozenArm F → A) := splitArmRecord F ends z (fun _ ↦ fill)
  have hr : Measurable r := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro s
    by_cases hi : i ∈ F
    · simpa only [r, splitArmRecord, dite_eq_left hi] using
        (measurable_pi_apply (⟨(i, s), hi⟩ : FrozenArm F)).prodMk
          (measurable_const (a := ends i s))
    · simpa only [r, splitArmRecord, dite_eq_right hi] using
        (measurable_const (a := (fill, ends i s)) : Measurable (fun _ : FrozenArm F → A ↦ (fill, ends i s)))
  let zd : I → OpenArmFreezeRecord A X := fun i s ↦ (fill, ends i s)
  have hEq : C.recordedSectionValid S F ends fill =
      r ⁻¹' {d | C.rules.final F d = F} ∩ {z | C.EndsSeparated S F zd ends} := by
    ext z
    simp only [recordedSectionValid, EndsSeparated, zd, r, splitArmRecord, mem_ofPred_eq, mem_inter_iff,
      mem_preimage, ite_self]
  rw [hEq]
  exact (hr (C.rules.measurableSet_final_eq h F F)).inter (MeasurableSet.const _)

variable (S F : Finset I) (ends : I → Fin 2 → X) (fill : A)

/-- The weight of the surviving paths at a given record, including the
restriction to the individual tests. The arm weights can include all local
bath and self interactions. -/
def recordedSectionDensity (w : RemainingArm F → ((FrozenArm F → A) × A) → ℝ≥0∞)
    (p : (FrozenArm F → A) × (RemainingArm F → A)) : ℝ≥0∞ :=
  (univ.pi (C.recordedSectionArmAllowed S F ends fill p.1)).indicator
    (fun y ↦ ∏ j, w j (p.1, y j)) p.2

theorem measurableSet_recordedSectionAllowed
    (hAllowed : ∀ j, MeasurableSet {p : (FrozenArm F → A) × A |
      p.2 ∈ C.recordedSectionArmAllowed S F ends fill p.1 j}) :
    MeasurableSet {p : (FrozenArm F → A) × (RemainingArm F → A) |
      p.2 ∈ univ.pi (C.recordedSectionArmAllowed S F ends fill p.1)} := by
  have hEq : {p : (FrozenArm F → A) × (RemainingArm F → A) |
        p.2 ∈ univ.pi (C.recordedSectionArmAllowed S F ends fill p.1)} =
      ⋂ j, (fun p : (FrozenArm F → A) × (RemainingArm F → A) ↦ (p.1, p.2 j)) ⁻¹'
        {p : (FrozenArm F → A) × A | p.2 ∈ C.recordedSectionArmAllowed S F ends fill p.1 j} := by
    ext p
    simp only [mem_ofPred_eq, mem_univ_pi, mem_iInter, mem_preimage]
  rw [hEq]
  exact MeasurableSet.iInter fun j ↦ (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) (hAllowed j)

theorem measurable_recordedSectionDensity
    (w : RemainingArm F → ((FrozenArm F → A) × A) → ℝ≥0∞) (hw : ∀ j, Measurable (w j))
    (hAllowed : ∀ j, MeasurableSet {p : (FrozenArm F → A) × A |
      p.2 ∈ C.recordedSectionArmAllowed S F ends fill p.1 j}) :
    Measurable (C.recordedSectionDensity S F ends fill w) := by
  have hp : Measurable (fun p : (FrozenArm F → A) × (RemainingArm F → A) ↦ ∏ j, w j (p.1, p.2 j)) :=
    Finset.measurable_prod _ fun j _ ↦
      (hw j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  convert hp.indicator (C.measurableSet_recordedSectionAllowed S F ends fill hAllowed) using 1
  funext p
  rfl

/-- The unnormalized kernel at a revealed frozen record. -/
def recordedSectionKernel (μ : RemainingArm F → Measure A) [∀ j, IsFiniteMeasure (μ j)]
    (w : RemainingArm F → ((FrozenArm F → A) × A) → ℝ≥0∞) :
    Kernel (FrozenArm F → A) (RemainingArm F → A) :=
  (Kernel.const _ (Measure.pi μ)).withDensity fun z y ↦ C.recordedSectionDensity S F ends fill w (z, y)

theorem isFiniteKernel_recordedSectionKernel (μ : RemainingArm F → Measure A) [∀ j, IsFiniteMeasure (μ j)]
    (w : RemainingArm F → ((FrozenArm F → A) × A) → ℝ≥0∞) (hBound : ∀ j p, w j p ≤ 1) :
    IsFiniteKernel (C.recordedSectionKernel S F ends fill μ w) := by
  apply Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top
  intro z y
  apply (indicator_le_self' (fun _ _ ↦ bot_le) y).trans
  exact Finset.prod_le_one fun j _ ↦ hBound j (z, y j)

/-- At a revealed record, the unnormalized kernel is the exact product
of the individually weighted paths restricted to their permitted sets. -/
theorem recordedSectionKernel_apply (μ : RemainingArm F → Measure A) [∀ j, IsFiniteMeasure (μ j)]
    (w : RemainingArm F → ((FrozenArm F → A) × A) → ℝ≥0∞) (hw : ∀ j, Measurable (w j))
    (hBound : ∀ j p, w j p ≤ 1)
    (hAllowed : ∀ j, MeasurableSet {p : (FrozenArm F → A) × A |
      p.2 ∈ C.recordedSectionArmAllowed S F ends fill p.1 j}) (z : FrozenArm F → A) :
    C.recordedSectionKernel S F ends fill μ w z =
      Measure.pi fun j ↦ ((μ j).withDensity (fun a ↦ w j (z, a))).restrict
        (C.recordedSectionArmAllowed S F ends fill z j) := by
  have hD := C.measurable_recordedSectionDensity S F ends fill w hw hAllowed
  have hUnc : Measurable (Function.uncurry (fun z y ↦ C.recordedSectionDensity S F ends fill w (z, y))) := hD
  have hA (j : RemainingArm F) : MeasurableSet (C.recordedSectionArmAllowed S F ends fill z j) := by
    change MeasurableSet (Prod.mk z ⁻¹' {p : (FrozenArm F → A) × A |
      p.2 ∈ C.recordedSectionArmAllowed S F ends fill p.1 j})
    exact measurable_prodMk_left (hAllowed j)
  have hW (j : RemainingArm F) : Measurable (fun a ↦ w j (z, a)) :=
    (hw j).comp measurable_prodMk_left
  have (j : RemainingArm F) : IsFiniteMeasure ((μ j).withDensity (fun a ↦ w j (z, a))) := by
    refine isFiniteMeasure_of_le (μ j) ?_
    calc
      _ ≤ (μ j).withDensity 1 := withDensity_mono (Eventually.of_forall fun a ↦ hBound j (z, a))
      _ = _ := withDensity_one
  unfold recordedSectionKernel
  rw [Kernel.withDensity_apply _ hUnc, Kernel.const_apply, ← Measure.restrict_pi_pi]
  exact (openArm_restrictProduct_withDensity μ _ hW _ (MeasurableSet.univ_pi hA)).symm

/-- The physical reference law can be restricted to a terminal freezing set
before the records are exposed. The resulting joint measure integrates the
valid frozen records against the kernel of weighted surviving arms. -/
theorem restrict_final_eq_compProd_recordedSectionKernel [MeasurableSpace X] (h : C.rules.MeasurableTests)
    (hFS : F ⊆ S) (ν : Measure (FrozenArm F → A)) [SFinite ν]
    (μ : RemainingArm F → Measure A) [∀ j, IsFiniteMeasure (μ j)]
    (w : RemainingArm F → ((FrozenArm F → A) × A) → ℝ≥0∞) (hw : ∀ j, Measurable (w j))
    (hBound : ∀ j p, w j p ≤ 1)
    (hAllowed : ∀ j, MeasurableSet {p : (FrozenArm F → A) × A |
      p.2 ∈ C.recordedSectionArmAllowed S F ends fill p.1 j}) :
    ((ν.prod (Measure.pi μ)).restrict {p | C.rules.final S (splitArmRecord F ends p.1 p.2) = F}).withDensity
      (fun p ↦ ∏ j, w j (p.1, p.2 j)) =
    (ν.restrict (C.recordedSectionValid S F ends fill)) ⊗ₘ C.recordedSectionKernel S F ends fill μ w := by
  let G := C.recordedSectionValid S F ends fill
  let U : Set ((FrozenArm F → A) × (RemainingArm F → A)) :=
    {p | p.2 ∈ univ.pi (C.recordedSectionArmAllowed S F ends fill p.1)}
  let E : Set ((FrozenArm F → A) × (RemainingArm F → A)) :=
    {p | C.rules.final S (splitArmRecord F ends p.1 p.2) = F}
  let g (p : (FrozenArm F → A) × (RemainingArm F → A)) := ∏ j, w j (p.1, p.2 j)
  let d := C.recordedSectionDensity S F ends fill w
  have hG : MeasurableSet G := C.measurableSet_recordedSectionValid h S F ends fill
  have hU : MeasurableSet U := C.measurableSet_recordedSectionAllowed S F ends fill hAllowed
  have hE : E = (G ×ˢ univ) ∩ U := by
    ext p
    simp only [E, U, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true]
    exact C.final_splitArmRecord_iff hFS ends fill p.1 p.2
  have hEm : MeasurableSet E := hE ▸ (hG.prod MeasurableSet.univ).inter hU
  have hD : Measurable d := C.measurable_recordedSectionDensity S F ends fill w hw hAllowed
  have hκ := C.isFiniteKernel_recordedSectionKernel S F ends fill μ w hBound
  have hκ' : IsFiniteKernel ((Kernel.const (FrozenArm F → A) (Measure.pi μ)).withDensity
      (fun z y ↦ d (z, y))) := hκ
  change ((ν.prod (Measure.pi μ)).restrict E).withDensity g =
    (ν.restrict G) ⊗ₘ (Kernel.const _ (Measure.pi μ)).withDensity (fun z y ↦ d (z, y))
  rw [Measure.compProd_withDensity (show Measurable (Function.uncurry (fun z y ↦ d (z, y))) from hD),
    Measure.compProd_const, ← Measure.restrict_univ (μ := Measure.pi μ), Measure.prod_restrict,
    ← withDensity_indicator hEm, ← withDensity_indicator (hG.prod MeasurableSet.univ)]
  simp only [Measure.restrict_univ]
  congr 1
  have hInd : d = U.indicator g := rfl
  rw [hE, hInd, indicator_indicator]

end
end BoseEinstein.OpenArmFreezeContext
