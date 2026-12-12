import BoseEinstein.LoopSplit
import BoseEinstein.VacancyFiberTail

/-!
# Product coordinates for paired branches and confinement classes
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Pair the two branches at each site. -/
def pairGroupBranches {I : Type*} (Ω Ψ : I → Type*) [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSpace (Ψ i)] : ((∀ i, Ω i) × (∀ i, Ψ i)) ≃ᵐ (∀ i, Ω i × Ψ i) where
  toFun x i := (x.1 i, x.2 i)
  invFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval (fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))
  measurable_invFun := (Measurable.of_eval (fun i ↦ (measurable_pi_apply i).fst)).prodMk
    (Measurable.of_eval (fun i ↦ (measurable_pi_apply i).snd))

set_option maxHeartbeats 1150000 in
/-- Products of the two independent branch laws can be paired group by
group, with the product of the branch laws at every label group. -/
theorem measurePreserving_pairGroupBranches (n : ℕ) :
    ∀ (Ω Ψ : Fin n → Type*) [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ψ i)]
      (μ : ∀ i, Measure (Ω i)) (ν : ∀ i, Measure (Ψ i)) [∀ i, IsFiniteMeasure (μ i)]
      [∀ i, IsFiniteMeasure (ν i)],
      MeasurePreserving (pairGroupBranches Ω Ψ) ((Measure.pi μ).prod (Measure.pi ν))
        (Measure.pi (fun i ↦ (μ i).prod (ν i))) := by
  induction n with
  | zero =>
    intro Ω Ψ _ _ μ ν _ _
    let _ : IsProbabilityMeasure (Measure.pi μ) := by
      refine ⟨?_⟩
      rw [← pi_univ, Measure.pi_pi, Fin.prod_univ_zero]
    let _ : IsProbabilityMeasure (Measure.pi ν) := by
      refine ⟨?_⟩
      rw [← pi_univ, Measure.pi_pi, Fin.prod_univ_zero]
    refine ⟨(pairGroupBranches Ω Ψ).measurable, ?_⟩
    refine (Measure.pi_eq ?_).symm
    intro A hA
    rw [Measure.map_apply (pairGroupBranches Ω Ψ).measurable (MeasurableSet.univ_pi hA),
      show univ.pi A = univ from by ext x; simp,
      preimage_univ, measure_univ, Fin.prod_univ_zero]
  | succ n ih =>
    intro Ω Ψ _ _ μ ν _ _
    let Ω' (i : Fin n) := Ω i.succ
    let Ψ' (i : Fin n) := Ψ i.succ
    let μ' (i : Fin n) := μ i.succ
    let ν' (i : Fin n) := ν i.succ
    let A := MeasurableEquiv.piFinSuccAbove Ω 0
    let B := MeasurableEquiv.piFinSuccAbove Ψ 0
    let C := MeasurableEquiv.piFinSuccAbove (fun i ↦ Ω i × Ψ i) 0
    have hA : MeasurePreserving A (Measure.pi μ) ((μ 0).prod (Measure.pi μ')) :=
      measurePreserving_piFinSuccAbove μ 0
    have hB : MeasurePreserving B (Measure.pi ν) ((ν 0).prod (Measure.pi ν')) :=
      measurePreserving_piFinSuccAbove ν 0
    have hC : MeasurePreserving C (Measure.pi (fun i ↦ (μ i).prod (ν i)))
        (((μ 0).prod (ν 0)).prod (Measure.pi (fun i ↦ (μ' i).prod (ν' i)))) :=
      measurePreserving_piFinSuccAbove (fun i ↦ (μ i).prod (ν i)) 0
    have hTail := ih Ω' Ψ' μ' ν'
    let E := (((A.prodCongr B).trans interleaveProducts).trans
      ((MeasurableEquiv.refl _).prodCongr (pairGroupBranches Ω' Ψ'))).trans C.symm
    have hE : MeasurePreserving E ((Measure.pi μ).prod (Measure.pi ν))
        (Measure.pi (fun i ↦ (μ i).prod (ν i))) :=
      (hC.symm C).comp (((MeasurePreserving.id ((μ 0).prod (ν 0))).prod hTail).comp
        ((measurePreserving_interleaveProducts (μ 0) (Measure.pi μ') (ν 0) (Measure.pi ν')).comp (hA.prod hB)))
    have hEq : (E : ((∀ i, Ω i) × (∀ i, Ψ i)) → ∀ i, Ω i × Ψ i) = pairGroupBranches Ω Ψ := by
      funext x
      apply C.injective
      change C (C.symm ((x.1 0, x.2 0), fun i : Fin n ↦ (x.1 i.succ, x.2 i.succ))) =
        C (pairGroupBranches Ω Ψ x)
      rw [C.apply_symm_apply]
      rfl
    rwa [hEq] at hE

/-- Separate the exterior and confined groups after their index set is fixed. -/
def splitConfinedGroups {I : Type*} [DecidableEq I] (Ω : I → Type*)
    [∀ i, MeasurableSpace (Ω i)] (S : Finset I) :
    (∀ i, Ω i) ≃ᵐ ((∀ i : {i // i ∉ S}, Ω i) × (∀ i : {i // i ∈ S}, Ω i)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd Ω (fun i ↦ i ∈ S)).trans MeasurableEquiv.prodComm

/-- Freezing the confinement set splits the product law into its
exterior and confined factors. -/
theorem measurePreserving_splitConfinedGroups {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] (S : Finset I)
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)] :
    MeasurePreserving (splitConfinedGroups Ω S) (Measure.pi μ)
      ((Measure.pi fun i : {i // i ∉ S} ↦ μ i).prod (Measure.pi fun i : {i // i ∈ S} ↦ μ i)) := by
  let μ₀ := Measure.pi fun i : {i // i ∉ S} ↦ μ i
  let μ₁ := Measure.pi fun i : {i // i ∈ S} ↦ μ i
  let E := MeasurableEquiv.piEquivPiSubtypeProd Ω (fun i ↦ i ∈ S)
  have hE : MeasurePreserving E (Measure.pi μ) (μ₁.prod μ₀) := by
    dsimp only [E, μ₀, μ₁]
    have hI : Finset.Subtype.fintype S = Subtype.fintype (fun i : I ↦ i ∈ S) := Subsingleton.elim _ _
    rw [hI]
    exact measurePreserving_piEquivPiSubtypeProd μ (fun i : I ↦ i ∈ S)
  exact (Measure.measurePreserving_swap (μ := μ₁) (ν := μ₀)).comp hE

end
end BoseEinstein
