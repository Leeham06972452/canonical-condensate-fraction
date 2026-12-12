import BoseEinstein.Occupation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Riemann sums on the momentum lattice

The momentum modes give the tags of a partition by half-open boxes.
The statement uses a positive real mesh, so it applies to arbitrary
box sides in the thermodynamic filter.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

/-- The momentum vector at integer mode `k` and mesh `h`. -/
def momentumGridPoint (h : ℝ) (k : Mode) : Fin 3 → ℝ :=
  fun j ↦ h * (k j : ℝ)

/-- The index of the half-open momentum cell containing the point. -/
def momentumGridIndex (h : ℝ) (x : Fin 3 → ℝ) : Mode :=
  fun j ↦ ⌊x j / h⌋

private def momentumGridCell (h : ℝ) (k : Mode) : Set (Fin 3 → ℝ) :=
  univ.pi (fun j ↦ Ico (h * (k j : ℝ)) (h * ((k j : ℝ) + 1)))

private theorem measurableSet_momentumGridCell (h : ℝ) (k : Mode) :
    MeasurableSet (momentumGridCell h k) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)

private theorem mem_momentumGridCell_iff {h : ℝ} (hh : 0 < h) (k : Mode) (x : Fin 3 → ℝ) :
    x ∈ momentumGridCell h k ↔ momentumGridIndex h x = k := by
  rw [momentumGridCell, mem_univ_pi, funext_iff]
  refine forall_congr' (fun j ↦ ?_)
  change h * (k j : ℝ) ≤ x j ∧ x j < h * ((k j : ℝ) + 1) ↔ ⌊x j / h⌋ = k j
  rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh, mul_comm h (k j : ℝ),
    mul_comm h ((k j : ℝ) + 1)]

private theorem volume_momentumGridCell {h : ℝ} (hh : 0 < h) (k : Mode) :
    volume (momentumGridCell h k) = ENNReal.ofReal (h ^ 3) := by
  rw [momentumGridCell, volume_pi_pi]
  have hv (j : Fin 3) :
      (volume : Measure ℝ) (Ico (h * (k j : ℝ)) (h * ((k j : ℝ) + 1))) = ENNReal.ofReal h := by
    rw [Real.volume_Ico]
    congr 1
    ring
  simp only [hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hh.le]

/-- The grid point differs from its cell coordinates by at most one mesh step. -/
theorem norm_momentumGridPoint_sub_le {h : ℝ} (hh : 0 < h) (x : Fin 3 → ℝ) :
    ‖momentumGridPoint h (momentumGridIndex h x) - x‖ ≤ h := by
  apply (pi_norm_le_iff_of_nonneg hh.le).2
  intro j
  let z : ℤ := ⌊x j / h⌋
  have h₁ := (le_div_iff₀ hh).1 (Int.floor_le (x j / h))
  have h₂ := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one (x j / h))
  change ‖h * (z : ℝ) - x j‖ ≤ h
  rw [Real.norm_eq_abs, abs_le]
  change (z : ℝ) * h ≤ x j at h₁
  change x j < ((z : ℝ) + 1) * h at h₂
  constructor <;> nlinarith

private theorem momentumGridSample_eq_sum {h : ℝ} (hh : 0 < h) (A : Finset Mode)
    (f : (Fin 3 → ℝ) → ℝ) (hzero : ∀ k ∉ A, f (momentumGridPoint h k) = 0)
    (x : Fin 3 → ℝ) :
    f (momentumGridPoint h (momentumGridIndex h x)) =
      ∑ k ∈ A, (momentumGridCell h k).indicator (fun _ ↦ f (momentumGridPoint h k)) x := by
  classical
  rw [Finset.sum_eq_single (momentumGridIndex h x)]
  · rw [indicator_of_mem ((mem_momentumGridCell_iff hh _ _).2 rfl)]
  · intro k _ hk
    rw [indicator_of_notMem (fun h ↦ hk (((mem_momentumGridCell_iff hh k x).1 h).symm))]
  · intro h
    rw [indicator_of_mem ((mem_momentumGridCell_iff hh _ _).2 rfl), hzero _ h]

private theorem integrable_momentumGridSummand {h : ℝ} (hh : 0 < h)
    (f : (Fin 3 → ℝ) → ℝ) (k : Mode) :
    Integrable ((momentumGridCell h k).indicator (fun _ ↦ f (momentumGridPoint h k))) volume :=
  (integrableOn_const (by rw [volume_momentumGridCell hh]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    (measurableSet_momentumGridCell h k)

private theorem integral_momentumGridSample {h : ℝ} (hh : 0 < h) (A : Finset Mode)
    (f : (Fin 3 → ℝ) → ℝ) (hzero : ∀ k ∉ A, f (momentumGridPoint h k) = 0) :
    (∫ x, f (momentumGridPoint h (momentumGridIndex h x))) =
      h ^ 3 * ∑ k ∈ A, f (momentumGridPoint h k) := by
  rw [show (fun x ↦ f (momentumGridPoint h (momentumGridIndex h x))) =
    (fun x ↦ ∑ k ∈ A, (momentumGridCell h k).indicator (fun _ ↦ f (momentumGridPoint h k)) x)
    from funext (momentumGridSample_eq_sum hh A f hzero)]
  rw [integral_finsetSum A (fun k _ ↦ integrable_momentumGridSummand hh f k), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_indicator (measurableSet_momentumGridCell h k), setIntegral_const, measureReal_def,
    volume_momentumGridCell hh, ENNReal.toReal_ofReal (pow_nonneg hh.le _), smul_eq_mul]

/-- The momentum-lattice sums for a bounded, boundedly supported, almost
everywhere continuous function converge to its Lebesgue integral. -/
theorem tendsto_momentumGrid_sum_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {h : ι → ℝ} (hh : ∀ i, 0 < h i) (ht : Tendsto h l (𝓝 0))
    {f : (Fin 3 → ℝ) → ℝ} {C R : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hR : ∀ x, R < ‖x‖ → f x = 0) (hcont : ∀ᵐ x ∂volume, ContinuousAt f x)
    (A : ι → Finset Mode) (hzero : ∀ i k, k ∉ A i → f (momentumGridPoint (h i) k) = 0) :
    Tendsto (fun i ↦ h i ^ 3 * ∑ k ∈ A i, f (momentumGridPoint (h i) k)) l
      (𝓝 (∫ x, f x)) := by
  let F (i : ι) (x : Fin 3 → ℝ) := f (momentumGridPoint (h i) (momentumGridIndex (h i) x))
  let B := Metric.closedBall (0 : Fin 3 → ℝ) (R + 1)
  have hI : Integrable (B.indicator (fun _ ↦ C)) volume :=
    (integrableOn_const (isCompact_closedBall (0 : Fin 3 → ℝ) (R + 1)).measure_ne_top).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hmeas (i : ι) : AEStronglyMeasurable (F i) volume := by
    have hsum := integrable_finsetSum (A i) (fun k _ ↦ integrable_momentumGridSummand (hh i) f k)
    rw [show F i = fun x ↦
      ∑ k ∈ A i, (momentumGridCell (h i) k).indicator (fun _ ↦ f (momentumGridPoint (h i) k)) x
      from funext (momentumGridSample_eq_sum (hh i) (A i) f (hzero i))]
    exact hsum.aestronglyMeasurable
  have hdom : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖F i x‖ ≤ B.indicator (fun _ ↦ C) x := by
    filter_upwards [(tendsto_order.1 ht).2 1 zero_lt_one] with i hi
    exact Filter.Eventually.of_forall (fun x ↦ by
      by_cases hmem : x ∈ B
      · rw [indicator_of_mem hmem]
        exact hC _
      · rw [indicator_of_notMem hmem]
        have hx : R + 1 < ‖x‖ := lt_of_not_ge (fun hle ↦ hmem (by
          simpa only [B, Metric.mem_closedBall, dist_zero_right] using hle))
        let y := momentumGridPoint (h i) (momentumGridIndex (h i) x)
        have hclose := norm_momentumGridPoint_sub_le (hh i) x
        have htri : ‖x‖ ≤ ‖y - x‖ + ‖y‖ := by
          calc
            ‖x‖ = ‖x - y + y‖ := by rw [sub_add_cancel]
            _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
            _ = _ := by rw [norm_sub_rev]
        change ‖f y‖ ≤ 0
        rw [hR y (by linarith)]
        exact norm_zero.le)
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun i ↦ F i x) l (𝓝 (f x)) := by
    filter_upwards [hcont] with x hx
    apply hx.tendsto.comp
    refine Metric.tendsto_nhds.2 (fun ε hε ↦ ?_)
    filter_upwards [(tendsto_order.1 ht).2 ε hε] with i hi
    rw [dist_eq_norm]
    exact (norm_momentumGridPoint_sub_le (hh i) x).trans_lt hi
  have h := tendsto_integral_filter_of_dominated_convergence
    (B.indicator (fun _ ↦ C)) (Filter.Eventually.of_forall hmeas) hdom hI hlim
  refine h.congr' (Filter.Eventually.of_forall (fun i ↦ ?_))
  exact integral_momentumGridSample (hh i) (A i) f (hzero i)

private theorem momentumGridSample_eq_tsum_ofReal {h : ℝ} (hh : 0 < h)
    (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    ENNReal.ofReal (f (momentumGridPoint h (momentumGridIndex h x))) =
      ∑' k, (momentumGridCell h k).indicator
        (fun _ ↦ ENNReal.ofReal (f (momentumGridPoint h k))) x := by
  rw [tsum_eq_single (momentumGridIndex h x)]
  · rw [indicator_of_mem ((mem_momentumGridCell_iff hh _ _).2 rfl)]
  · intro k hk
    exact indicator_of_notMem (fun h ↦ hk (((mem_momentumGridCell_iff hh k x).1 h).symm)) _

private theorem measurable_momentumGridSample_ofReal {h : ℝ} (hh : 0 < h)
    (f : (Fin 3 → ℝ) → ℝ) :
    Measurable (fun x ↦ ENNReal.ofReal (f (momentumGridPoint h (momentumGridIndex h x)))) := by
  simp_rw [momentumGridSample_eq_tsum_ofReal hh f]
  exact Measurable.tsum fun k ↦ measurable_const.indicator (measurableSet_momentumGridCell h k)

private theorem measurable_momentumGridSample {h : ℝ} (hh : 0 < h)
    (f : (Fin 3 → ℝ) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    Measurable (fun x ↦ f (momentumGridPoint h (momentumGridIndex h x))) := by
  have heq : (fun x ↦ (ENNReal.ofReal (f (momentumGridPoint h (momentumGridIndex h x)))).toReal) =
      (fun x ↦ f (momentumGridPoint h (momentumGridIndex h x))) :=
    funext (fun _ ↦ ENNReal.toReal_ofReal (hf _))
  rw [← heq]
  exact (measurable_momentumGridSample_ofReal hh f).ennreal_toReal

private theorem integral_momentumGridSample_tsum {h : ℝ} (hh : 0 < h)
    (f : (Fin 3 → ℝ) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : Summable (fun k ↦ f (momentumGridPoint h k))) :
    (∫ x, f (momentumGridPoint h (momentumGridIndex h x))) =
      h ^ 3 * ∑' k, f (momentumGridPoint h k) := by
  have hlin : (∫⁻ x, ENNReal.ofReal (f (momentumGridPoint h (momentumGridIndex h x)))) =
      ENNReal.ofReal (h ^ 3 * ∑' k, f (momentumGridPoint h k)) := by
    simp_rw [momentumGridSample_eq_tsum_ofReal hh f]
    rw [lintegral_tsum (fun k ↦ (measurable_const.indicator (measurableSet_momentumGridCell h k)).aemeasurable)]
    simp_rw [lintegral_indicator_const (measurableSet_momentumGridCell h _), volume_momentumGridCell hh,
      mul_comm _ (ENNReal.ofReal (h ^ 3))]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hf (momentumGridPoint h k)) hs,
      ← ENNReal.ofReal_mul (pow_nonneg hh.le _)]
  have hm := measurable_momentumGridSample hh f hf
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ hf (momentumGridPoint h (momentumGridIndex h x)))).1
    (hlin.trans_ne ENNReal.ofReal_ne_top)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ hf (momentumGridPoint h
    (momentumGridIndex h x))) hi.aestronglyMeasurable, hlin,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hh.le _) (tsum_nonneg fun k ↦ hf (momentumGridPoint h k)))]

/-- Momentum-lattice sums converge for a nonnegative function whose fine-grid
samples have a common integrable majorant. -/
theorem tendsto_momentumGrid_tsum_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {h : ι → ℝ} (hh : ∀ i, 0 < h i) (ht : Tendsto h l (𝓝 0))
    {f G : (Fin 3 → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) (hG : Integrable G volume)
    (hdom : ∀ i, h i ≤ 1 → ∀ x, f (momentumGridPoint (h i) (momentumGridIndex (h i) x)) ≤ G x)
    (hcont : ∀ᵐ x ∂volume, ContinuousAt f x)
    (hs : ∀ i, Summable (fun k ↦ f (momentumGridPoint (h i) k))) :
    Tendsto (fun i ↦ h i ^ 3 * ∑' k, f (momentumGridPoint (h i) k)) l (𝓝 (∫ x, f x)) := by
  let F (i : ι) (x : Fin 3 → ℝ) := f (momentumGridPoint (h i) (momentumGridIndex (h i) x))
  have hnonneg (i : ι) (x : Fin 3 → ℝ) : 0 ≤ F i x := hf _
  have hmeas (i : ι) : Measurable (F i) := measurable_momentumGridSample (hh i) f hf
  have hb : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖F i x‖ ≤ G x := by
    filter_upwards [(tendsto_order.1 ht).2 1 zero_lt_one] with i hi
    exact Eventually.of_forall (fun x ↦ (Real.norm_of_nonneg (hnonneg i x)).trans_le (hdom i hi.le x))
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun i ↦ F i x) l (𝓝 (f x)) := by
    filter_upwards [hcont] with x hx
    apply hx.tendsto.comp
    refine Metric.tendsto_nhds.2 (fun ε hε ↦ ?_)
    filter_upwards [(tendsto_order.1 ht).2 ε hε] with i hi
    rw [dist_eq_norm]
    exact (norm_momentumGridPoint_sub_le (hh i) x).trans_lt hi
  have h := tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall fun i ↦ (hmeas i).aestronglyMeasurable) hb hG hlim
  exact h.congr' (Eventually.of_forall fun i ↦ integral_momentumGridSample_tsum (hh i) f hf (hs i))

end
end BoseEinstein
