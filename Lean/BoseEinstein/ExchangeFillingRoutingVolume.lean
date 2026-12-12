import BoseEinstein.ExchangeFillingScreeningIsometryWave
import BoseEinstein.ExchangeFillingSpectatorRotationWave

/-! Position measures before and after splitting off a discarded species. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]

local notation "Position" => X ⊕ Y
local notation "Routed" => (X ⊕ Y) ⊕ Y

/-- Undo the retained or discarded tag of a single position. -/
def exchangeFillingForgetRoute : Routed → Position := Sum.elim id Sum.inr

/-- Read the discarded tag of a position. -/
def exchangeFillingReadRoute : Routed → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

/-- Add a discarded tag to an auxiliary position when the route calls for it. -/
def exchangeFillingTagRoute (d : Bool) : Position → Routed :=
  if d then Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr else Sum.inl

theorem measurable_exchangeFillingForgetRoute :
    Measurable (exchangeFillingForgetRoute : Routed → Position) := measurable_id.sumElim measurable_inr

theorem measurable_exchangeFillingReadRoute : Measurable (exchangeFillingReadRoute : Routed → Bool) :=
  measurable_const.sumElim measurable_const

theorem measurable_exchangeFillingTagRoute (d : Bool) :
    Measurable (exchangeFillingTagRoute d : Position → Routed) := by
  cases d
  · exact measurable_inl
  · exact (measurable_inl.comp measurable_inl).sumElim measurable_inr

omit [MeasurableSpace X] [MeasurableSpace Y] in
@[simp] theorem exchangeFillingForgetRoute_tag (d : Bool) (x : Position) :
    exchangeFillingForgetRoute (exchangeFillingTagRoute d x) = x := by
  cases d <;> cases x <;> rfl

omit [MeasurableSpace X] [MeasurableSpace Y] in
@[simp] theorem exchangeFillingReadRoute_tag_false (x : Position) :
    exchangeFillingReadRoute (exchangeFillingTagRoute false x) = false := by cases x <;> rfl

omit [MeasurableSpace X] [MeasurableSpace Y] in
@[simp] theorem exchangeFillingReadRoute_tag_true (y : Y) :
    exchangeFillingReadRoute (exchangeFillingTagRoute true (Sum.inr y : Position)) = true := rfl

variable (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

local notation "inputVolume" => exchangeFillingWithSpectatorMeasure μ ν
local notation "outputVolume" => exchangeFillingWithSpectatorMeasure inputVolume ν

/-- Valid untagged positions for a specified route of all labels. -/
def exchangeFillingValidRoute (d : ι → Bool) : Set (ι → Position) :=
  univ.pi fun i ↦ if d i then range Sum.inr else univ

theorem measurableSet_exchangeFillingValidRoute (d : ι → Bool) :
    MeasurableSet (exchangeFillingValidRoute d : Set (ι → Position)) := by
  apply MeasurableSet.univ_pi
  intro i
  cases h : d i
  · exact MeasurableSet.univ
  · exact measurableSet_range_inr

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem exchangeFillingInputVolume_restrict_auxiliary :
    (inputVolume).restrict (range Sum.inr) = ν.map (Sum.inr : Y → Position) := by
  ext S hS
  rw [Measure.restrict_apply hS, exchangeFillingWithSpectatorMeasure, Measure.add_apply,
    Measure.map_apply measurable_inl (hS.inter measurableSet_range_inr),
    Measure.map_apply measurable_inr (hS.inter measurableSet_range_inr),
    Measure.map_apply measurable_inr hS, preimage_inter, preimage_inter]
  have hL : (Sum.inl : X → Position) ⁻¹' range Sum.inr = ∅ := by
    ext x
    simp
  have hR : (Sum.inr : Y → Position) ⁻¹' range Sum.inr = univ := preimage_range Sum.inr
  rw [hL, hR, inter_empty, inter_univ, measure_empty, zero_add]

private def exchangeFillingBranchMeasure (d : Bool) : Measure Position :=
  if d then ν.map Sum.inr else inputVolume

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem exchangeFillingBranchMeasure_eq_restrict (d : Bool) :
    exchangeFillingBranchMeasure μ ν d =
      (inputVolume).restrict (if d then range Sum.inr else univ) := by
  cases d
  · simp [exchangeFillingBranchMeasure]
  · exact (exchangeFillingInputVolume_restrict_auxiliary μ ν).symm

private instance exchangeFillingBranchMeasure_finite (d : Bool) :
    IsFiniteMeasure (exchangeFillingBranchMeasure μ ν d) := by
  rw [exchangeFillingBranchMeasure_eq_restrict]
  change IsFiniteMeasure ((μ.map Sum.inl + ν.map Sum.inr).restrict _)
  infer_instance

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem exchangeFillingBranchMeasure_map (d : Bool) :
    (exchangeFillingBranchMeasure μ ν d).map (exchangeFillingTagRoute d) =
      if d then ν.map (Sum.inr : Y → Routed) else (inputVolume).map Sum.inl := by
  cases d
  · rfl
  · change (ν.map Sum.inr).map (exchangeFillingTagRoute true) = ν.map Sum.inr
    rw [Measure.map_map (measurable_exchangeFillingTagRoute true) measurable_inr]
    rfl

set_option maxHeartbeats 700000 in
/-- The triply tagged position volume equals the sum of the pushforwards
of precisely the valid untagged subsets. -/
theorem exchangeFillingRoutedVolume_pi [DecidableEq ι] :
    (Measure.pi fun _ : ι ↦ outputVolume) = ∑ d : ι → Bool,
      ((Measure.pi fun _ : ι ↦ inputVolume).restrict (exchangeFillingValidRoute d)).map
        (fun x i ↦ exchangeFillingTagRoute (d i) (x i)) := by
  change (Measure.pi fun _ : ι ↦
      ((inputVolume).map (Sum.inl : Position → Routed) + ν.map (Sum.inr : Y → Routed))) = _
  let _ : IsFiniteMeasure inputVolume := by
    unfold exchangeFillingWithSpectatorMeasure
    infer_instance
  apply Measure.pi_eq
  intro T hT
  symm
  rw [Measure.finsetSum_apply]
  calc
    _ = ∏ i, ((inputVolume).map Sum.inl (T i) + ν.map Sum.inr (T i)) := rfl
    _ = ∏ i, ∑ b : Bool, ((exchangeFillingBranchMeasure μ ν b).map
          (exchangeFillingTagRoute b)) (T i) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [exchangeFillingBranchMeasure_map, Fintype.sum_bool, Bool.false_eq_true,
        ite_false, ite_true]
      exact add_comm _ _
    _ = ∑ d : ι → Bool, ∏ i, ((exchangeFillingBranchMeasure μ ν (d i)).map
          (exchangeFillingTagRoute (d i))) (T i) :=
      Fintype.prod_sum (fun i d ↦ ((exchangeFillingBranchMeasure μ ν d).map
        (exchangeFillingTagRoute d)) (T i))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [exchangeFillingValidRoute, Measure.restrict_pi_pi]
      simp_rw [← exchangeFillingBranchMeasure_eq_restrict]
      rw [Measure.pi_map_pi (fun i ↦ (measurable_exchangeFillingTagRoute (X := X) (Y := Y) (d i)).aemeasurable),
        Measure.pi_pi]

omit [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] in
theorem exchangeFillingReadRoute_tag_valid {d : ι → Bool} {x : ι → Position}
    (hx : x ∈ exchangeFillingValidRoute d) :
    (fun i ↦ exchangeFillingReadRoute (exchangeFillingTagRoute (d i) (x i))) = d := by
  funext i
  have hi := hx i (mem_univ i)
  cases hd : d i
  · simp
  · change x i ∈ (if d i then range Sum.inr else univ) at hi
    simp only [hd, ite_true] at hi
    obtain ⟨y, hy⟩ := hi
    rw [← hy, exchangeFillingReadRoute_tag_true]

/-- Forgetting the tags preserves absolute continuity with respect to
untagged product volume, so representatives can be transported safely. -/
theorem exchangeFillingForgetRoute_quasiMeasurePreserving [DecidableEq ι] :
    Measure.QuasiMeasurePreserving
      (fun z : ι → Routed ↦ fun i ↦ exchangeFillingForgetRoute (z i))
      (Measure.pi fun _ : ι ↦ outputVolume) (Measure.pi fun _ : ι ↦ inputVolume) := by
  let f := fun z : ι → Routed ↦ fun i ↦ exchangeFillingForgetRoute (z i)
  have hf : Measurable f := Measurable.of_eval
    fun i ↦ measurable_exchangeFillingForgetRoute.comp (measurable_pi_apply i)
  refine ⟨hf, Measure.AbsolutelyContinuous.mk fun T hT hZero ↦ ?_⟩
  rw [Measure.map_apply hf hT, exchangeFillingRoutedVolume_pi μ ν, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro d _
  let g := fun x : ι → Position ↦ fun i ↦ exchangeFillingTagRoute (d i) (x i)
  have hg : Measurable g := Measurable.of_eval
    fun i ↦ (measurable_exchangeFillingTagRoute (d i)).comp (measurable_pi_apply i)
  change _root_.MeasureTheory.Measure.map g _ (f ⁻¹' T) = 0
  rw [Measure.map_apply hg (hT.preimage hf), ← preimage_comp]
  have hfg : f ∘ g = id := by
    funext x i
    exact exchangeFillingForgetRoute_tag (d i) (x i)
  rw [hfg, preimage_id]
  exact Measure.restrict_le_self.absolutelyContinuous hZero

end
end BoseEinstein
