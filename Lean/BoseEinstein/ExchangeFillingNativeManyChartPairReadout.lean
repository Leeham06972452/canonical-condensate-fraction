import BoseEinstein.ExchangeFillingNativeManyChartLabelled

/-! Exact measured pair observables for a simultaneous native chart exchange. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

open private coefficient destination rotateLabel_eq_sum measurable_updatePoint lintegral_split_label
  insertAt update_insertNth measurable_coefficient from BoseEinstein.ExchangeFillingNativeManyChartLabelled

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable {m : ℕ}

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)

set_option maxHeartbeats 1000000 in
private theorem lintegral_pair_rotateLabel_of_other {a b k : Fin (m + 1)} (hka : a ≠ k) (hkb : b ≠ k)
    (U : (Fin (m + 1) → Point) → ℂ) (hU : Measurable U)
    (w : Point × Point → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ x, ENNReal.ofReal (‖F.rotateLabel k U x‖ ^ 2) * w (x a, x b) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * w (x a, x b) ∂μ := by
  have hV := F.measurable_rotateLabel k hU
  have hEval : Measurable (fun x : Fin (m + 1) → Point ↦ (x a, x b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hW : Measurable (fun x : Fin (m + 1) → Point ↦ w (x a, x b)) := hw.comp hEval
  have hf : Measurable (fun x ↦ ENNReal.ofReal (‖F.rotateLabel k U x‖ ^ 2) * w (x a, x b)) :=
    (ENNReal.measurable_ofReal.comp (hV.norm.pow_const 2)).mul hW
  have hg : Measurable (fun x ↦ ENNReal.ofReal (‖U x‖ ^ 2) * w (x a, x b)) :=
    (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)).mul hW
  rw [lintegral_split_label k _ hf, lintegral_split_label k _ hg]
  apply lintegral_congr
  intro y
  let X := insertAt k (.inl 0) y
  have hUpdate : Measurable (fun t : Point ↦ Function.update X k t) :=
    (measurable_updatePoint k).comp (measurable_const.prodMk measurable_id)
  have h := F.lintegral_norm_sq_rotateLabel k U X (hU.comp hUpdate) (hV.comp hUpdate)
  have hIns (t : Point) : insertAt k t y = Function.update X k t := (update_insertNth k t y).symm
  simp only [hIns, Function.update_of_ne hka, Function.update_of_ne hkb]
  have hft : Measurable (fun t : Point ↦ ENNReal.ofReal (‖F.rotateLabel k U (Function.update X k t)‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hV.comp hUpdate).norm.pow_const 2)
  have hgt : Measurable (fun t : Point ↦ ENNReal.ofReal (‖U (Function.update X k t)‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hU.comp hUpdate).norm.pow_const 2)
  rw [lintegral_mul_const _ hft, lintegral_mul_const _ hgt, h]

private theorem lintegral_pair_rotate_of_other {a b : Fin (m + 1)}
    (order : List (Fin (m + 1))) (ha : a ∉ order) (hb : b ∉ order)
    (U : (Fin (m + 1) → Point) → ℂ) (hU : Measurable U)
    (w : Point × Point → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ x, ENNReal.ofReal (‖F.rotate order U x‖ ^ 2) * w (x a, x b) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * w (x a, x b) ∂μ := by
  induction order with
  | nil => rfl
  | cons k tail ih =>
    have ha' := not_or.mp (show ¬ (a = k ∨ a ∈ tail) from fun h ↦ ha (List.mem_cons.mpr h))
    have hb' := not_or.mp (show ¬ (b = k ∨ b ∈ tail) from fun h ↦ hb (List.mem_cons.mpr h))
    change (∫⁻ x, ENNReal.ofReal (‖F.rotateLabel k (F.rotate tail U) x‖ ^ 2) * w (x a, x b) ∂μ) = _
    rw [F.lintegral_pair_rotateLabel_of_other ha'.1 hb'.1 (F.rotate tail U)
      (F.measurable_lintegral_norm_sq_rotate tail U hU).1 w hw]
    exact ih ha'.2 hb'.2

/-- All other native rotations leave a measured two-label observable
unchanged, even when every auxiliary torus is present. -/
theorem lintegral_pair_rotate_eq_twoLabels (order : List (Fin (m + 1))) (hOrder : order.Nodup)
    {a b : Fin (m + 1)} (hab : a ≠ b) (ha : a ∈ order) (hb : b ∈ order)
    (U : (Fin (m + 1) → Point) → ℂ) (hU : Measurable U)
    (w : Point × Point → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ x, ENNReal.ofReal (‖F.rotate order U x‖ ^ 2) * w (x a, x b) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖F.rotate [a, b] U x‖ ^ 2) * w (x a, x b) ∂μ := by
  let other := (order.erase a).erase b
  have hb' : b ∈ order.erase a := List.mem_erase_of_ne hab.symm |>.mpr hb
  have hApp : ([a, b] ++ other).Perm (other ++ [a, b]) := List.perm_append_comm
  have hPerm : order.Perm (other ++ [a, b]) :=
    (List.perm_cons_erase ha).trans (((List.perm_cons_erase hb').cons a).trans hApp)
  have hOutA : a ∉ other := fun h ↦ hOrder.not_mem_erase (List.mem_of_mem_erase h)
  have hOutB : b ∉ other := (hOrder.erase a).not_mem_erase
  rw [F.rotate_eq_of_perm hPerm U]
  change (∫⁻ x, ENNReal.ofReal (‖(other ++ [a, b]).foldr F.rotateLabel U x‖ ^ 2) * w (x a, x b) ∂μ) = _
  rw [List.foldr_append]
  exact F.lintegral_pair_rotate_of_other other hOutA hOutB (F.rotate [a, b] U)
    (F.measurable_lintegral_norm_sq_rotate [a, b] U hU).1 w hw

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The pair amplitude is the exact product of the two native one-label transitions. -/
theorem rotate_pair_eq_sum {a b : Fin (m + 1)} (hab : a ≠ b)
    (U : (Fin (m + 1) → Point) → ℂ) (x : Fin (m + 1) → Point) :
    F.rotate [a, b] U x = ∑ k : Option C, ∑ l : Option C,
      coefficient F k (x a) * coefficient F l (x b) *
        U (Function.update (Function.update x a (destination F k (x a))) b (destination F l (x b))) := by
  change F.rotateLabel a (F.rotateLabel b U) x = _
  simp_rw [rotateLabel_eq_sum, Function.update_of_ne hab.symm, Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 1100000 in
/-- Whenever the actual incoming transitions are screened, a measured
upper-chart pair has exactly its pre-rotation charge times its stay coefficients. -/
theorem lintegral_pair_rotate_eq_stay {a b : Fin (m + 1)} (hab : a ≠ b)
    (order : List (Fin (m + 1))) (hOrder : order.Nodup) (ha : a ∈ order) (hb : b ∈ order)
    (U : (Fin (m + 1) → Point) → ℂ) (hU : Measurable U)
    (w : Point × Point → ℝ≥0∞) (hw : Measurable w)
    (hScreen : ∀ x k l, w (x a, x b) ≠ 0 → (k ≠ none ∨ l ≠ none) →
      coefficient F k (x a) * coefficient F l (x b) *
        U (Function.update (Function.update x a (destination F k (x a))) b (destination F l (x b))) = 0) :
    (∫⁻ x, ENNReal.ofReal (‖F.rotate order U x‖ ^ 2) * w (x a, x b) ∂μ) =
    ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) *
      (ENNReal.ofReal (‖coefficient F none (x a) * coefficient F none (x b)‖ ^ 2) * w (x a, x b)) ∂μ := by
  rw [F.lintegral_pair_rotate_eq_twoLabels order hOrder hab ha hb U hU w hw]
  apply lintegral_congr
  intro x
  by_cases hW : w (x a, x b) = 0
  · simp [hW]
  have hStay : F.rotate [a, b] U x = coefficient F none (x a) * coefficient F none (x b) * U x := by
    rw [F.rotate_pair_eq_sum hab]
    let A (k l : Option C) := coefficient F k (x a) * coefficient F l (x b) *
      U (Function.update (Function.update x a (destination F k (x a))) b (destination F l (x b)))
    change (∑ k, ∑ l, A k l) = _
    rw [Finset.sum_eq_single none]
    · rw [Finset.sum_eq_single none]
      · simp only [A, destination, id_eq, Function.update_eq_self]
      · exact fun l _ hl ↦ hScreen x none l hW (Or.inr hl)
      · simp
    · exact fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ hScreen x k l hW (Or.inl hk)
    · simp
  rw [hStay, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  ac_rfl

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
