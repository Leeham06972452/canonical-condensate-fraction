import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Adjacent differences from a one-sided finite-volume defect

The discrete estimate bounds one adjacent difference by averages of its
neighbors on both sides. In the convex thermodynamic limit, closing the
gap between these bounds proves differentiability and convergence of
the adjacent differences.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The change in a sequence when the index increases from `j` to `j+1`. -/
def adjacentDifference (F : ℕ → ℝ) (j : ℕ) : ℝ := F (j + 1) - F j

private theorem sum_adjacentDifference (F : ℕ → ℝ) (j m : ℕ) :
    (∑ i ∈ Finset.range m, adjacentDifference F (j + i)) = F (j + m) - F j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIndex : j + m.succ = j + m + 1 := by omega
    rw [Finset.sum_range_succ, ih, adjacentDifference, hIndex]
    ring

/-- Control of the upward jumps of adjacent differences on a finite
interval bounds the middle difference by the neighboring secants. -/
theorem adjacentDifference_between_secants (F : ℕ → ℝ) {j m : ℕ} (hm : 0 < m) (hmj : m ≤ j)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hDefect : ∀ i, j - m ≤ i → i < j + m →
      adjacentDifference F (i + 1) ≤ adjacentDifference F i + δ) :
    (F (j + 1 + m) - F (j + 1)) / (m : ℝ) - (m : ℝ) * δ ≤ adjacentDifference F j ∧
      adjacentDifference F j ≤ (F j - F (j - m)) / (m : ℝ) + (m : ℝ) * δ := by
  have hChain (i k : ℕ) (hi : j - m ≤ i) (hk : i + k ≤ j + m) :
      adjacentDifference F (i + k) ≤ adjacentDifference F i + (k : ℝ) * δ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, Nat.cast_succ]
      have h₁ := hDefect (i + k) (by omega) (by omega)
      have h₂ := ih (by omega)
      linarith
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  constructor
  · have hSum : (∑ i ∈ Finset.range m, adjacentDifference F (j + 1 + i)) ≤
        (m : ℝ) * (adjacentDifference F j + (m : ℝ) * δ) := by
      calc
        _ ≤ ∑ _i ∈ Finset.range m, (adjacentDifference F j + (m : ℝ) * δ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hil : i < m := Finset.mem_range.mp hi
          rw [show j + 1 + i = j + (i + 1) by omega]
          exact (hChain j (i + 1) (by omega) (by omega)).trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hil)) hδ))
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [sum_adjacentDifference] at hSum
    have hSecant := (div_le_iff₀' hmR).mpr hSum
    linarith
  · have hSum : (m : ℝ) * (adjacentDifference F j - (m : ℝ) * δ) ≤
        ∑ i ∈ Finset.range m, adjacentDifference F (j - m + i) := by
      calc
        _ = ∑ _i ∈ Finset.range m, (adjacentDifference F j - (m : ℝ) * δ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          have hil : i < m := Finset.mem_range.mp hi
          have h₁ := hChain (j - m + i) (m - i) (by omega) (by omega)
          rw [show j - m + i + (m - i) = j by omega] at h₁
          have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m i)) hδ
          linarith
    rw [sum_adjacentDifference, Nat.sub_add_cancel hmj] at hSum
    have hSecant := (le_div_iff₀' hmR).mpr hSum
    linarith

private theorem tendsto_secants_of_convexOn {f : ℝ → ℝ} {s : Set ℝ} {d : ℝ}
    (hf : ConvexOn ℝ s f) (hd : d ∈ interior s) :
    Tendsto (fun t : ℝ ↦ slope f d (d - t)) (𝓝[>] (0 : ℝ)) (𝓝 (derivWithin f (Iio d) d)) ∧
      Tendsto (fun t : ℝ ↦ slope f d (d + t)) (𝓝[>] (0 : ℝ)) (𝓝 (derivWithin f (Ioi d) d)) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hL : Tendsto (fun t : ℝ ↦ d - t) (𝓝[>] (0 : ℝ)) (𝓝[<] d) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sub_zero] using tendsto_const_nhds.sub ht
    · exact hpos.mono fun t ht₀ ↦ sub_lt_self d ht₀
  have hR : Tendsto (fun t : ℝ ↦ d + t) (𝓝[>] (0 : ℝ)) (𝓝[>] d) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [add_zero] using tendsto_const_nhds.add ht
    · exact hpos.mono fun t ht₀ ↦ lt_add_of_pos_right d ht₀
  exact ⟨((hasDerivWithinAt_iff_tendsto_slope' (show d ∉ Iio d from lt_irrefl d)).mp
      (hf.hasDerivWithinAt_leftDeriv_of_mem_interior hd)).comp hL,
    ((hasDerivWithinAt_iff_tendsto_slope' (show d ∉ Ioi d from lt_irrefl d)).mp
      (hf.hasDerivWithinAt_rightDeriv_of_mem_interior hd)).comp hR⟩

/-- If adjacent differences lie between thermodynamic secants with an
error at most proportional to the span, they converge to the derivative
of the limiting convex energy. -/
theorem adjacentDifference_tendsto_of_convex_secants {α : Type*} {l : Filter α} [l.NeBot]
    (A : α → ℝ) {f : ℝ → ℝ} {s : Set ℝ} {d : ℝ} (hf : ConvexOn ℝ s f)
    (hd : d ∈ interior s) (C : ℝ)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ L R : α → ℝ,
        Tendsto L l (𝓝 (slope f d (d + t) - C * t)) ∧
        Tendsto R l (𝓝 (slope f d (d - t) + C * t)) ∧
        ∀ᶠ x in l, L x ≤ A x ∧ A x ≤ R x) :
    HasDerivAt f (derivWithin f (Iio d) d) d ∧ Tendsto A l (𝓝 (derivWithin f (Iio d) d)) := by
  let fL := derivWithin f (Iio d) d
  let fR := derivWithin f (Ioi d) d
  obtain ⟨hL, hR⟩ := tendsto_secants_of_convexOn hf hd
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun t : ℝ ↦ C * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul ht
  have hLower : Tendsto (fun t : ℝ ↦ slope f d (d + t) - C * t) (𝓝[>] (0 : ℝ)) (𝓝 fR) := by
    simpa only [sub_zero] using hR.sub hc
  have hUpper : Tendsto (fun t : ℝ ↦ slope f d (d - t) + C * t) (𝓝[>] (0 : ℝ)) (𝓝 fL) := by
    simpa only [add_zero] using hL.add hc
  have hfRL : fR ≤ fL := by
    refine le_of_tendsto_of_tendsto hLower hUpper ?_
    filter_upwards [h] with t ht
    obtain ⟨L, R, hLT, hRT, hB⟩ := ht
    exact le_of_tendsto_of_tendsto hLT hRT (hB.mono fun _ hx ↦ hx.1.trans hx.2)
  have hEq : fL = fR := le_antisymm (hf.leftDeriv_le_rightDeriv_of_mem_interior hd) hfRL
  constructor
  · apply hasDerivAt_iff_tendsto_slope_left_right.mpr
    have hl := hf.hasDerivWithinAt_leftDeriv_of_mem_interior hd
    have hr := hf.hasDerivWithinAt_rightDeriv_of_mem_interior hd
    refine ⟨(hasDerivWithinAt_iff_tendsto_slope' (show d ∉ Iio d from lt_irrefl d)).mp hl, ?_⟩
    change Tendsto (slope f d) (𝓝[>] d) (𝓝 fL)
    rw [hEq]
    exact (hasDerivWithinAt_iff_tendsto_slope' (show d ∉ Ioi d from lt_irrefl d)).mp hr
  · change Tendsto A l (𝓝 fL)
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨t, hOk, hA⟩ := (h.and ((tendsto_order.1 hLower).1 a (hEq ▸ ha))).exists
      obtain ⟨L, R, hLT, _, hB⟩ := hOk
      filter_upwards [(tendsto_order.1 hLT).1 a hA, hB] with x hx hxr
      exact hx.trans_le hxr.1
    · intro a ha
      obtain ⟨t, hOk, hA⟩ := (h.and ((tendsto_order.1 hUpper).2 a ha)).exists
      obtain ⟨L, R, _, hRT, hB⟩ := hOk
      filter_upwards [(tendsto_order.1 hRT).2 a hA, hB] with x hx hxr
      exact hxr.2.trans_lt hx

private theorem continuousAt_slope_of_ne_of_continuousAt {f : ℝ → ℝ} {x y : ℝ}
    (hf : ContinuousAt f y) (hxy : y ≠ x) : ContinuousAt (slope f x) y := by
  rw [slope_fun_def_field]
  exact (hf.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hxy)

/-- An everywhere differentiable convex free energy has a continuous derivative on its open interval. -/
theorem continuousOn_deriv_of_convexOn_open {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ConvexOn ℝ s f) (hfd : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    ContinuousOn (deriv f) s := by
  intro d hd
  have hd' : d ∈ interior s := by rwa [hs.interior_eq]
  obtain ⟨hL, hR⟩ := tendsto_secants_of_convexOn hf hd'
  rw [(hfd d hd).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio d)] at hL
  rw [(hfd d hd).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi d)] at hR
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hLeft : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), d - t ∈ s := by
    have h : Tendsto (fun t : ℝ ↦ d - t) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ht
    exact h.eventually (hs.mem_nhds hd)
  have hRight : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), d + t ∈ s := by
    have h : Tendsto (fun t : ℝ ↦ d + t) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
      simpa only [add_zero] using tendsto_const_nhds.add ht
    exact h.eventually (hs.mem_nhds hd)
  change Tendsto (deriv f) (𝓝[s] d) (𝓝 (deriv f d))
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨t, ht₀, hds, hlt⟩ := (hpos.and (hLeft.and ((tendsto_order.1 hL).1 a ha))).exists
    have hdL : d - t < d := sub_lt_self d ht₀
    have hbound : a < slope f (d - t) d := (slope_comm f d (d - t)) ▸ hlt
    have hSl := continuousAt_slope_of_ne_of_continuousAt (hfd d hd).continuousAt hdL.ne'
    filter_upwards [((tendsto_order.1 hSl.tendsto).1 a hbound).filter_mono nhdsWithin_le_nhds,
      (eventually_gt_nhds hdL).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hdy hys
    exact hy.trans_le (hf.slope_le_deriv hds hys hdy (hfd y hys))
  · intro a ha
    obtain ⟨t, ht₀, hds, hlt⟩ := (hpos.and (hRight.and ((tendsto_order.1 hR).2 a ha))).exists
    have hdR : d < d + t := lt_add_of_pos_right d ht₀
    have hbound : slope f (d + t) d < a := (slope_comm f d (d + t)) ▸ hlt
    have hSl := continuousAt_slope_of_ne_of_continuousAt (hfd d hd).continuousAt hdR.ne
    filter_upwards [((tendsto_order.1 hSl.tendsto).2 a hbound).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hdR).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hdy hys
    rw [slope_comm] at hy
    exact (hf.deriv_le_slope hys hds hdy (hfd y hys)).trans_lt hy

end
end BoseEinstein
