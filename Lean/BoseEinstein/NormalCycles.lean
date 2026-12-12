import BoseEinstein.Rescaling
import BoseEinstein.Renewal

/-!
# The normal-phase cycle estimates

A finite set of short cycles supplies a uniform renewal margin whenever
the rescaled ideal density is above one. The second cycle inequality in
Section 2 then bounds the zero-mode count by the sum of a geometric series.
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

/-- The duration-\(k+1\) ideal cycle coefficient in the rescaled units. -/
def idealCycleCoefficient (β : ℝ) (k : ℕ) : ℝ :=
  (((k : ℝ) + 1) * β) ^ (-(3 / 2 : ℝ))

theorem idealCycleCoefficient_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    0 < idealCycleCoefficient β k := Real.rpow_pos_of_pos (by positivity) _

private theorem exists_tiltedCycleSum_gt {m : ℝ} (hm : m < zetaThreeHalves) :
    ∃ M : ℕ, 0 < M ∧ ∃ z : ℝ, 0 < z ∧ z < 1 ∧
      m < ∑ k ∈ Finset.range M, z ^ (k + 1) * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  let c (k : ℕ) := ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  have hs : Summable c := by
    simpa only [c, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow.2 (by norm_num : -(3 / 2 : ℝ) < -1))
  have ht : Tendsto (fun M ↦ ∑ k ∈ Finset.range M, c k) atTop (𝓝 zetaThreeHalves) :=
    hs.hasSum.tendsto_sum_nat
  obtain ⟨M, hM, hSum⟩ := (((tendsto_order.1 ht).1 m hm).and (eventually_gt_atTop (0 : ℕ))).exists
  let f (z : ℝ) := ∑ k ∈ Finset.range M, z ^ (k + 1) * c k
  have hf : Continuous f :=
    continuous_finsetSum _ (fun k _ ↦ (continuous_id.pow _).mul continuous_const)
  have h1 : m < f 1 := by simpa only [f, one_pow, one_mul] using hM
  have hev : ∀ᶠ z in 𝓝 1, m < f z := (tendsto_order.1 hf.continuousAt).1 _ h1
  obtain ⟨ε, hε, hnear⟩ := Metric.mem_nhds_iff.1 hev
  let s := min (ε / 2) (1 / 2)
  have hs0 : 0 < s := lt_min (half_pos hε) (by norm_num)
  have hsε : s < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hs1 : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨M, hSum, 1 - s, by linarith, by linarith, hnear ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hs0]
  exact hsε

/-- The choices of truncation and tilt work for every inverse temperature
whose ideal density exceeds one by the given margin. -/
theorem exists_uniform_normal_cycle_margin {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∃ z : ℝ, 0 < z ∧ z < 1 ∧
      ∀ β > 0, 1 + δ ≤ zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) →
        1 + δ / 2 < ∑ k ∈ Finset.range M, z ^ (k + 1) * idealCycleCoefficient β k := by
  let ratio := (1 + δ / 2) / (1 + δ)
  have hden : 0 < 1 + δ := by positivity
  have hratio : ratio < 1 := (div_lt_one hden).2 (by linarith)
  obtain ⟨M, hM, z, hz, hz1, hsum⟩ := exists_tiltedCycleSum_gt (m := ratio * zetaThreeHalves)
    (mul_lt_of_lt_one_left zetaThreeHalves_pos hratio)
  refine ⟨M, hM, z, hz, hz1, fun β hβ hnormal ↦ ?_⟩
  let w := β ^ (-(3 / 2 : ℝ))
  have hw : 0 < w := Real.rpow_pos_of_pos hβ _
  have hfactor :
      (∑ k ∈ Finset.range M, z ^ (k + 1) * idealCycleCoefficient β k) =
        (∑ k ∈ Finset.range M, z ^ (k + 1) * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) * w := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [idealCycleCoefficient, Real.mul_rpow (by positivity) hβ.le, mul_assoc]
  rw [hfactor]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hsum hw)
  have hnum : 0 ≤ 1 + δ / 2 := by positivity
  calc
    1 + δ / 2 = ratio * (1 + δ) := (div_mul_cancel₀ _ hden.ne').symm
    _ ≤ ratio * (zetaThreeHalves * w) := mul_le_mul_of_nonneg_left hnormal (div_nonneg hnum hden.le)
    _ = (ratio * zetaThreeHalves) * w := (mul_assoc _ _ _).symm

/-- Integrating the open-cycle bound in equation (3) leaves one
partition ratio per cycle length. A geometric ratio bound makes that
sum bounded independently of the particle number. -/
theorem count_le_geometric_of_cycleRatios {N : ℕ} {n₀ C z : ℝ} {Z : ℕ → ℝ}
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hz1 : z < 1)
    (hcount : n₀ ≤ ∑ k ∈ Finset.range N, Z (N - (k + 1)) / Z N)
    (hratio : ∀ k, k ≤ N → Z (N - k) / Z N ≤ C * z ^ k) :
    n₀ ≤ C * z / (1 - z) := by
  have hgeo : HasSum (fun k : ℕ ↦ (C * z) * z ^ k) ((C * z) * (1 - z)⁻¹) :=
    (hasSum_geometric_of_lt_one hz hz1).mul_left (C * z)
  calc
    n₀ ≤ ∑ k ∈ Finset.range N, Z (N - (k + 1)) / Z N := hcount
    _ ≤ ∑ k ∈ Finset.range N, (C * z) * z ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      exact (hratio (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.1 hk))).trans_eq
        (by rw [pow_succ', ← mul_assoc])
    _ ≤ C * z / (1 - z) := by
      rw [div_eq_mul_inv, ← hgeo.tsum_eq]
      exact hgeo.summable.sum_le_tsum _ (fun k _ ↦ mul_nonneg (mul_nonneg hC hz) (pow_nonneg hz k))

end
end BoseEinstein
