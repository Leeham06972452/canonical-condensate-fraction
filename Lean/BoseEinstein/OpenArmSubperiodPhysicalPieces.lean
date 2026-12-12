import BoseEinstein.OpenArmFreezePhysicalFactors
import BoseEinstein.OpenArmPinnedChainArray

/-! # The physical arm portions of the two subperiod branches -/
namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

@[simp] theorem openArmSingletonPathEquiv_apply (b : Box)
    (ω : ConfigurationPath b.particles b.side) (i : Fin b.particles) (s : Time) (j : Fin 1) :
    openArmSingletonPathEquiv b ω i s j = ω s i := rfl

@[simp] theorem openArmSingletonPathEquiv_symm_apply (b : Box)
    (ω : Fin b.particles → ConfigurationPath 1 b.side) (s : Time) (i : Fin b.particles) :
    (openArmSingletonPathEquiv b).symm ω s i = ω i s 0 := rfl

namespace OpenArmFreezeContext

variable {b : Box} {A Ω X P V : Type*} [MeasurableSpace A] [MeasurableSpace Ω]

/-- Within a subperiod arm portion each trajectory occupies the full
normalized time interval. The actual relative duration is carried by the
physical interaction factor. -/
def subperiodArmInterval (_ : Fin b.particles) (_ : Unit) : OpenArmCutInterval :=
  ⟨0, 1, by change (0 : ℝ) < 1; exact zero_lt_one⟩

theorem subperiodArmInterval_cover (i : Fin b.particles) (s : Time) :
    ∃! k, s ∈ (subperiodArmInterval i k).owned := by
  refine ⟨(), ?_, fun k _ ↦ Subsingleton.elim _ _⟩
  simp only [subperiodArmInterval, OpenArmCutInterval.owned, ↓reduceIte,
    OpenArmCutInterval.whole, mem_Icc]
  exact s.property

/-- In half-branch `d`, original label `i` is the arm of mark `assign i`.
The trajectory can depend on its recorded endpoints and its own pin sample. -/
def subperiodArmPieces (F : Finset (Fin b.particles)) (d : Fin 2)
    (assign : Equiv.Perm (Fin b.particles))
    (trajectory : (Fin b.particles × Fin 2) → Ω → A → ConfigurationPath 1 b.side)
    (hm : ∀ j, Measurable (fun w : Ω × A ↦ trajectory j w.1 w.2)) :
    PhysicalPieces (b := b) F A Ω (fun _ ↦ Unit) where
  owner i _ := if h : assign i ∈ F then none else some ⟨(assign i, d), h⟩
  read i _ p :=
    if h : assign i ∈ F then trajectory (assign i, d) p.1.1 (p.1.2 ⟨(assign i, d), h⟩)
    else p.2.elim (fun _ ↦ ContinuousMap.const _ 0) (trajectory (assign i, d) p.1.1)
  read_measurable i _ := by
    by_cases h : assign i ∈ F
    · simp only [h, dite_true]
      exact (hm (assign i, d)).comp (measurable_fst.fst.prodMk
        ((measurable_pi_apply (⟨(assign i, d), h⟩ : FrozenArm F)).comp measurable_fst.snd))
    · simp only [h, dite_false]
      let D := MeasurableEquiv.prodSumDistrib (Ω × (FrozenArm F → A)) Unit A
      let read : ((Ω × (FrozenArm F → A)) × Unit) ⊕ ((Ω × (FrozenArm F → A)) × A) →
          ConfigurationPath 1 b.side := Sum.elim (fun _ ↦ ContinuousMap.const _ 0)
        (fun z ↦ trajectory (assign i, d) z.1.1 z.2)
      have hRead : Measurable read := measurable_const.sumElim
        ((hm (assign i, d)).comp (measurable_fst.fst.prodMk measurable_snd))
      have hComp : read ∘ D = fun p ↦
          p.2.elim (fun _ ↦ ContinuousMap.const _ 0) (trajectory (assign i, d) p.1.1) := by
        funext p
        obtain ⟨z, _ | a⟩ := p <;> rfl
      rw [← hComp]
      exact hRead.comp D.measurable

/-- Restore the original half-branch label order from paths stored by mark. -/
def subperiodArmConfiguration (d : Fin 2) (assign : Equiv.Perm (Fin b.particles))
    (trajectory : (Fin b.particles × Fin 2) → Ω → A → ConfigurationPath 1 b.side)
    (p : Ω × ((Fin b.particles × Fin 2) → A)) : ConfigurationPath b.particles b.side :=
  (openArmSingletonPathEquiv b).symm (fun i ↦ trajectory (assign i, d) p.1 (p.2 (assign i, d)))

theorem measurable_subperiodArmConfiguration (d : Fin 2) (assign : Equiv.Perm (Fin b.particles))
    (trajectory : (Fin b.particles × Fin 2) → Ω → A → ConfigurationPath 1 b.side)
    (hm : ∀ j, Measurable (fun w : Ω × A ↦ trajectory j w.1 w.2)) :
    Measurable (subperiodArmConfiguration d assign trajectory) :=
  (openArmSingletonPathEquiv b).symm.measurable.comp (Measurable.of_eval fun i ↦
    (hm (assign i, d)).comp (measurable_fst.prodMk ((measurable_pi_apply (assign i, d)).comp measurable_snd)))

theorem subperiodArmConfiguration_piecePath (F : Finset (Fin b.particles)) (d : Fin 2)
    (assign : Equiv.Perm (Fin b.particles))
    (trajectory : (Fin b.particles × Fin 2) → Ω → A → ConfigurationPath 1 b.side)
    (hm : ∀ j, Measurable (fun w : Ω × A ↦ trajectory j w.1 w.2))
    (p : Ω × ((Fin b.particles × Fin 2) → A)) (i : Fin b.particles) (k : Unit) :
    let q := exposeFrozenArmArray F p
    (subperiodArmInterval i k).piecePath b i (subperiodArmConfiguration d assign trajectory p) =
      (subperiodArmPieces F d assign trajectory hm).path i k q.1 q.2 := by
  intro q
  have htime (s : Time) : (subperiodArmInterval i k).globalTime s = s := by
    apply Subtype.ext
    change 0 + (1 - 0) * (s : ℝ) = s
    ring
  apply ContinuousMap.ext
  intro s
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp only [OpenArmCutInterval.piecePath_apply, subperiodArmConfiguration,
    openArmSingletonPathEquiv_symm_apply, htime]
  by_cases h : assign i ∈ F
  · simp only [PhysicalPieces.path, subperiodArmPieces, h, dite_true]
    rfl
  · simp only [PhysicalPieces.path, subperiodArmPieces, h, dite_false, Sum.elim_inr]
    rfl

end OpenArmFreezeContext
end
end BoseEinstein
