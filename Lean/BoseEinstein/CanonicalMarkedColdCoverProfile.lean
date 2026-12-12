import BoseEinstein.CanonicalMarkedColdVisitMajorant
import BoseEinstein.CanonicalMarkedColdHeatMass
import BoseEinstein.SparseSiteTorusEnvelope

/-! # The physical site-cover profile of the short-arc bridge majorant -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- The least clipped distance to a ball in a nonempty finite cover. -/
def coldCoverDistance {ι : Type*} [Fintype ι] [Nonempty ι] (L : SideLength)
    (R : ℝ) (center : ι → Torus L) (x : Torus L) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ max 0 (torusDistance L (center i) x - R))

/-- The open union of the inspected site balls. -/
def coldCoverRegion {ι : Type*} (L : SideLength) (R : ℝ) (center : ι → Torus L) : Set (Torus L) :=
  {x | ∃ i, torusDistance L (center i) x < R}

private theorem continuous_coldCoverDistanceFrom (L : SideLength) (center : Torus L) :
    Continuous (fun x : Torus L ↦ torusDistance L center x) := by
  simp_rw [torusDistance_comm L center]
  exact continuous_torusDistance_right L center

set_option maxHeartbeats 650000 in
theorem isOpen_coldCoverRegion {ι : Type*} (L : SideLength) (R : ℝ) (center : ι → Torus L) :
    IsOpen (coldCoverRegion L R center) := by
  rw [show coldCoverRegion L R center = ⋃ i, {x | torusDistance L (center i) x < R} by
    ext x
    simp [coldCoverRegion]]
  apply isOpen_iUnion
  intro i
  exact isOpen_lt (continuous_coldCoverDistanceFrom L (center i)) continuous_const

theorem continuous_coldCoverDistance {ι : Type*} [Fintype ι] [Nonempty ι] (L : SideLength)
    (R : ℝ) (center : ι → Torus L) : Continuous (coldCoverDistance L R center) := by
  unfold coldCoverDistance
  apply Continuous.finset_inf'_apply Finset.univ_nonempty
  intro i _
  exact continuous_const.max ((continuous_coldCoverDistanceFrom L (center i)).sub continuous_const)

theorem coldCoverDistance_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (L : SideLength)
    (R : ℝ) (center : ι → Torus L) (x : Torus L) : 0 ≤ coldCoverDistance L R center x := by
  exact Finset.le_inf' _ _ (fun _ _ ↦ le_max_left _ _)

theorem coldCoverDistance_le_torusDistance {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (R : ℝ) (center : ι → Torus L) (x y : Torus L)
    (hy : y ∈ coldCoverRegion L R center) : coldCoverDistance L R center x ≤ torusDistance L x y := by
  obtain ⟨i, hi⟩ := hy
  unfold coldCoverDistance
  refine (Finset.inf'_le _ (Finset.mem_univ i)).trans (max_le ?_ ?_)
  · unfold torusDistance
    exact Real.sqrt_nonneg _
  · have h := torusDistance_triangle L (center i) y x
    rw [torusDistance_comm L y x] at h
    linarith

private theorem exp_neg_clipped_sq_le_siteEnvelope {c K t r B D : ℝ}
    (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (hr : 0 < r) (htK : t ≤ K * r ^ 2) :
    Real.exp (-c * max 0 (D - B * r) ^ 2 / t) ≤
      Real.exp (B + 1 / (4 * (c / K))) * Real.exp (-D / r) := by
  let d := max 0 (D - B * r)
  let v := d / r
  let a := c / K
  have ha : 0 < a := div_pos hc hK
  have hD : D / r ≤ B + v := by
    apply (div_le_iff₀ hr).2
    have hd : D - B * r ≤ d := le_max_right _ _
    rw [add_mul, show v * r = d by exact div_mul_cancel₀ _ hr.ne']
    linarith
  have hTime : a * v ^ 2 ≤ c * d ^ 2 / t := by
    have h : c * d ^ 2 / (K * r ^ 2) ≤ c * d ^ 2 / t :=
      div_le_div_of_nonneg_left (by positivity) ht htK
    rw [show c * d ^ 2 / (K * r ^ 2) = a * v ^ 2 by dsimp only [a, v]; rw [div_pow]; ring] at h
    exact h
  have hYoung : v - a * v ^ 2 ≤ 1 / (4 * a) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * a)).mpr
    nlinarith only [sq_nonneg (2 * a * v - 1)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -c * d ^ 2 / t ≤ B + 1 / (4 * a) + -D / r
  rw [neg_mul, neg_div, neg_div]
  linarith

/-- The Gaussian localization for the physical cover is bounded by a
constant times the manuscript's sparse exponential envelope. The
constant is independent of the number and placement of the sites. -/
theorem coldCoverGaussian_le_sparseTorusEnvelope {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) {c K t r : ℝ}
    (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (hr : 0 < r) (htK : t ≤ K * r ^ 2) (B : ℝ)
    (x : Torus L) :
    ENNReal.ofReal (Real.exp (-c * coldCoverDistance L (B * r) center x ^ 2 / t)) ≤
      ENNReal.ofReal (Real.exp (B + 1 / (4 * (c / K)))) * sparseTorusEnvelope L r center x := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
    (fun i ↦ max 0 (torusDistance L (center i) x - B * r))
  unfold coldCoverDistance
  rw [he]
  have h := ENNReal.ofReal_le_ofReal
    (exp_neg_clipped_sq_le_siteEnvelope (B := B) (D := torusDistance L (center i) x) hc hK ht hr htK)
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)] at h
  let F (j : ι) := ENNReal.ofReal (Real.exp (-torusDistance L (center j) x / r))
  have hSingle : F i ≤ ∑ j : ι, F j := Finset.single_le_sum (fun _ _ ↦ zero_le) hi
  exact h.trans (mul_le_mul' le_rfl hSingle)

/-- The Gaussian profile has at most the cover cardinality times the
fine volume, with the same size-independent constant as its envelope. -/
theorem lintegral_coldCoverGaussian_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) {c K t r : ℝ}
    (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (hr : 0 < r) (htK : t ≤ K * r ^ 2) (B : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-c * coldCoverDistance L (B * r) center x ^ 2 / t))) ≤
      ENNReal.ofReal (Real.exp (B + 1 / (4 * (c / K)))) *
        ((Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal ((6 * r) ^ 3)) := by
  apply (lintegral_mono (coldCoverGaussian_le_sparseTorusEnvelope L center hc hK ht hr htK B)).trans
  rw [lintegral_const_mul _ (measurable_sparseTorusEnvelope L r center)]
  exact mul_le_mul' le_rfl (lintegral_sparseTorusEnvelope_le L center hr)

end
end BoseEinstein
