import BoseEinstein.VacancyFiberTail

/-!
# Measurable vacancy conditioning by exterior paths
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem measurableSet_family_fiber {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A : X → Set Y} (hA : MeasurableSet {p : X × Y | p.2 ∈ A p.1}) (x : X) :
    MeasurableSet (A x) := by
  let F : Y → X × Y := Prod.mk x
  have hF : Measurable F := measurable_const.prodMk measurable_id
  change MeasurableSet (F ⁻¹' {p : X × Y | p.2 ∈ A p.1})
  exact hA.preimage hF

theorem measurable_groupVacancyProbability_family {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    {A U : X → Set Y}
    (hA : MeasurableSet {p : X × Y | p.2 ∈ A p.1})
    (hU : MeasurableSet {p : X × Y | p.2 ∈ U p.1}) :
    Measurable (fun x ↦ groupVacancyProbability μ (A x) (U x)) := by
  let P := {p : X × Y | p.2 ∈ A p.1}
  let Q := {p : X × Y | p.2 ∈ U p.1}
  have hDen : Measurable (fun x ↦ μ (Prod.mk x ⁻¹' P)) := measurable_measure_prodMk_left hA
  have hNum : Measurable (fun x ↦ μ (Prod.mk x ⁻¹' (P ∩ Q))) := measurable_measure_prodMk_left (hA.inter hU)
  exact hNum.ennreal_toReal.div hDen.ennreal_toReal

theorem measurableSet_groupAcceptance_family
    {X I : Type*} [MeasurableSpace X] [Fintype I] {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] {A : X → ∀ i, Set (Ω i)}
    (hA : ∀ i, MeasurableSet {p : X × Ω i | p.2 ∈ A p.1 i}) :
    MeasurableSet {p : X × (∀ i, Ω i) | p.2 ∈ univ.pi (A p.1)} := by
  have hEq : {p : X × (∀ i, Ω i) | p.2 ∈ univ.pi (A p.1)} =
      ⋂ i, (fun p : X × (∀ i, Ω i) ↦ (p.1, p.2 i)) ⁻¹' {p : X × Ω i | p.2 ∈ A p.1 i} := by
    ext p
    simp only [mem_ofPred_eq, mem_univ_pi, mem_iInter, mem_preimage]
  rw [hEq]
  exact MeasurableSet.iInter (fun i ↦ (hA i).preimage
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem measurableSet_groupLowVacancyEvent_family
    {X I : Type*} [MeasurableSpace X] [Fintype I] {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] {A U : X → ∀ i, Set (Ω i)}
    (hA : ∀ i, MeasurableSet {p : X × Ω i | p.2 ∈ A p.1 i})
    (hU : ∀ i, MeasurableSet {p : X × Ω i | p.2 ∈ U p.1 i})
    (q : ℝ) :
    MeasurableSet {p : X × (∀ i, Ω i) | p.2 ∈ groupLowVacancyEvent (A p.1) (U p.1) q} := by
  classical
  let Labels (p : X × (∀ i, Ω i)) : I → Bool := groupVacancyLabels (U p.1) p.2
  have hL : Measurable Labels := by
    apply Measurable.of_eval
    intro i
    apply measurable_to_bool
    have hEq : (fun p ↦ Labels p i) ⁻¹' {true} =
        (fun p : X × (∀ i, Ω i) ↦ (p.1, p.2 i)) ⁻¹' {p : X × Ω i | p.2 ∈ U p.1 i} := by
      ext p
      simp [Labels, groupVacancyLabels]
    rw [hEq]
    exact (hU i).preimage (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hC : Measurable (fun p ↦ selectedSiteCount (Labels p)) :=
    (measurable_of_finite (selectedSiteCount (I := I))).comp hL
  exact (measurableSet_groupAcceptance_family hA).inter (measurableSet_le hC measurable_const)

end
end BoseEinstein
