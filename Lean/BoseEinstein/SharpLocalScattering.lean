import BoseEinstein.LocalGridMeasureAssembly
import BoseEinstein.ScatteringLocalSlice

/-!
# Sharp local scattering with isolated partners

Section 4.4 charges the high-wave kinetic energy once per distinguished
coordinate. Isolation guarantees disjoint scattering balls in that coordinate.
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set
open scoped Classical ENNReal

noncomputable section

/-- Partners separated by more than twice the scattering radius from every
other partner of the distinguished coordinate. -/
def isolatedScatteringPartners {ι : Type*} (s : Finset ι) (y : ι → Position)
    (l : ℝ) : Finset ι :=
  s.filter fun j ↦ ∀ k ∈ s, k ≠ j → 2 * l < dist (y j) (y k)

/-- The balls over the isolated partners are disjoint. -/
theorem disjoint_ball_of_mem_isolatedScatteringPartners {ι : Type*}
    {s : Finset ι} {y : ι → Position} {l : ℝ} {j k : ι}
    (hj : j ∈ isolatedScatteringPartners s y l) (hk : k ∈ s) (hjk : j ≠ k) :
    Disjoint (ball (y j) l) (ball (y k) l) := by
  have hDist := (Finset.mem_filter.mp hj).2 k hk hjk.symm
  refine Set.disjoint_left.mpr fun x hxj hxk ↦ ?_
  have hjx : dist (y j) x < l := (dist_comm (y j) x).trans_lt (mem_ball.mp hxj)
  linarith only [hDist, dist_triangle (y j) x (y k), hjx, mem_ball.mp hxk]

/-- Doubling the scattering balls for a cutoff leaves bounded overlap,
uniformly in the radius and the number of partners. -/
theorem card_isolatedScatteringPartners_closedBall_double_le {ι : Type*} (s : Finset ι)
    (y : ι → Position) {l : ℝ} (hl : 0 < l) (x : Position) :
    ((isolatedScatteringPartners s y l).filter (fun j ↦ x ∈ closedBall (y j) (2 * l))).card ≤ 27 := by
  let t := (isolatedScatteringPartners s y l).filter (fun j ↦ x ∈ closedBall (y j) (2 * l))
  let B (j : ι) := ball (y j) l
  have hDisj : PairwiseDisjoint (↑t : Set ι) B := by
    intro j hj k hk hjk
    exact disjoint_ball_of_mem_isolatedScatteringPartners (Finset.mem_filter.mp hj).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1 hjk
  have hSub : (⋃ j ∈ t, B j) ⊆ ball x (3 * l) := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨j, hj⟩
    rcases mem_iUnion.mp hj with ⟨hjt, hzj⟩
    have hxy := mem_closedBall.mp (Finset.mem_filter.mp hjt).2
    have hzy := mem_ball.mp hzj
    apply mem_ball.mpr
    rw [dist_comm x (y j)] at hxy
    linarith only [hxy, hzy, dist_triangle z (y j) x]
  let k : ℝ := Real.pi * 4 / 3
  have hk : 0 < k := by dsimp [k]; positivity
  have hVol (a : Position) {r : ℝ} (hr : 0 ≤ r) :
      volume (ball a r) = ENNReal.ofReal (r ^ 3 * k) := by
    rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_mul (pow_nonneg hr _), ENNReal.ofReal_pow hr]
  have hPack := measure_mono (μ := (volume : Measure Position)) hSub
  rw [measure_biUnion_finset hDisj (fun _ _ ↦ measurableSet_ball), hVol x (by positivity)] at hPack
  simp only [B, hVol _ hl.le, Finset.sum_const, nsmul_eq_mul] at hPack
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPack
  have hR : 0 ≤ (3 * l) ^ 3 * k := by positivity
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hl.le 3) hk.le), ENNReal.toReal_ofReal hR] at hReal
  have hBound : (t.card : ℝ) * (l ^ 3 * k) ≤ 27 * (l ^ 3 * k) :=
    hReal.trans_eq (by ring)
  exact_mod_cast le_of_mul_le_mul_right hBound (mul_pos (pow_pos hl _) hk)

/-- The kinetic energy density of the high-wave component. -/
def localScatteringKineticDensity (H : Position → ℂ) (x : Position) : ℝ :=
  rescaledKineticCoefficient *
    ∑ d, ‖fderiv ℝ H x (EuclideanSpace.basisFun (Fin 3) ℝ d)‖ ^ 2

/-- Half of the ordered interaction density for this partner. -/
def localScatteringPotentialDensity (V : ℝ → ℝ) (ψ : Position → ℂ)
    (y x : Position) : ℝ := V ‖x - y‖ / 2 * ‖ψ x‖ ^ 2

/-- The coherent shell average centered at the selected partner. -/
def localScatteringAverage (μr : Measure ℝ) (ψ : Position → ℂ) (y : Position) : ℂ :=
  ∫ x, ψ (x + y) ∂scatteringShellLaw μr

private theorem integral_add_right_ball (f : Position → ℝ) (y : Position) (l : ℝ) :
    (∫ x in ball (0 : Position) l, f (x + y)) = ∫ x in ball y l, f x := by
  have hEq (x : Position) : x + y ∈ ball y l ↔ x ∈ ball (0 : Position) l := by
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  rw [← integral_add_right_eq_self ((ball y l).indicator f) y]
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by simp only [indicator, hEq x]

set_option maxHeartbeats 1200000 in
/-- Section 4.4 summed over the isolated partners of one position slice.
The complete ordered potential sum bounds the local interaction costs, and
disjointness bounds the local kinetic costs by the single slice kinetic energy.
The two derivative errors retain their separate sums for use with Sobolev bounds. -/
theorem sharpLocalScattering_slice_isolatedPartners {ι : Type*} (s : Finset ι)
    (y : ι → Position) {V : ℝ → ℝ} {H F : Position → ℂ}
    {μr : Measure ℝ} [IsProbabilityMeasure μr] {a l r₀ C q ε : ℝ}
    (M₁ M₂ : ι → ℝ) (ha : 0 ≤ a) (hr₀ : 0 ≤ r₀) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hV : ∀ r, 0 ≤ V r) (hMeas : Measurable V) (hBound : ∀ r, ‖V r‖ ≤ C)
    (hRange : ∀ r, r₀ < r → V r = 0)
    (hMass : (∫ x in ball (0 : Position) l, V ‖x‖ / 2) ≤ q)
    (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 2 F)
    (hGrad : ∀ j ∈ isolatedScatteringPartners s y l,
      ∀ x ∈ closedBall (y j) r₀, ‖fderiv ℝ F x‖ ≤ M₁ j)
    (hM₂ : ∀ j ∈ isolatedScatteringPartners s y l, 0 ≤ M₂ j)
    (hHess : ∀ j ∈ isolatedScatteringPartners s y l,
      ∀ x ∈ closedBall (y j) l, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ M₂ j)
    (hSupp : ∀ᵐ r ∂μr, a < r ∧ r ≤ l)
    (hCenter : (∫ x : Position, x ∂scatteringShellLaw μr) = 0)
    (hProfile : ∀ r, a < r → r ≤ l → HasNormalizedScatteringProfile V a r)
    (hK : Integrable (localScatteringKineticDensity H))
    (hψ : Integrable (fun x ↦ ‖H x + F x‖ ^ 2)) :
    let J := isolatedScatteringPartners s y l
    let ψ (x : Position) := H x + F x
    (1 - ε) ^ 2 * a * (∑ j ∈ J, ‖localScatteringAverage μr ψ (y j)‖ ^ 2) -
      ((1 - ε) / ε) * (q * r₀ ^ 2 * (∑ j ∈ J, (M₁ j) ^ 2) +
        (1 - ε) * a * l ^ 4 * (∑ j ∈ J, (M₂ j) ^ 2)) ≤
      (1 - ε) * (∫ x, localScatteringKineticDensity H x) +
        ∑ j ∈ s, ∫ x, localScatteringPotentialDensity V ψ (y j) x := by
  let J := isolatedScatteringPartners s y l
  let ψ (x : Position) := H x + F x
  let K := localScatteringKineticDensity H
  let P (j : ι) := localScatteringPotentialDensity V ψ (y j)
  have hε' : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2.le
  have hP₀ (j : ι) (x : Position) : 0 ≤ P j x :=
    mul_nonneg (div_nonneg (hV _) (by norm_num)) (sq_nonneg _)
  have hPmeas (j : ι) : Measurable (P j) :=
    ((hMeas.comp (continuous_id.sub continuous_const).norm.measurable).div_const 2).mul
      ((hH.continuous.add hF.continuous).norm.pow 2).measurable
  have hP (j : ι) : Integrable (P j) := by
    refine (hψ.const_mul (C / 2)).mono' (hPmeas j).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hP₀ j x)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_abs_self _ |>.trans (hBound _)) (by norm_num)) (sq_nonneg _)
  have hK₀ (x : Position) : 0 ≤ K x :=
    mul_nonneg rescaledKineticCoefficient_pos.le (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have hLocal (j : ι) (hj : j ∈ J) :
      (1 - ε) ^ 2 * a * ‖localScatteringAverage μr ψ (y j)‖ ^ 2 -
        ((1 - ε) / ε) * (q * r₀ ^ 2 * (M₁ j) ^ 2 + (1 - ε) * a * l ^ 4 * (M₂ j) ^ 2) ≤
      (1 - ε) * (∫ x in ball (y j) l, K x) + ∫ x in ball (y j) l, P j x := by
    have hTrans (R : ℝ) (x : Position) (hx : x ∈ closedBall (0 : Position) R) :
        x + y j ∈ closedBall (y j) R := by
      simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using hx
    have hShiftH : ContDiff ℝ 1 (fun x ↦ H (x + y j)) := hH.comp (contDiff_id.add contDiff_const)
    have hShiftF : ContDiff ℝ 2 (fun x ↦ F (x + y j)) := hF.comp (contDiff_id.add contDiff_const)
    have hShiftDerivF : fderiv ℝ (fun x ↦ F (x + y j)) = fun x ↦ fderiv ℝ F (x + y j) :=
      funext fun _ ↦ fderiv_comp_add_right _
    have h := scatteringFrozenWave_slice_ge_averaged (μr := μr) ha hr₀ hε hV hMeas hBound hRange
      hShiftH hShiftF (fun x hx ↦ by rw [fderiv_comp_add_right]; exact hGrad j hj _ (hTrans r₀ x hx))
      (hM₂ j hj) (fun x hx ↦ by
        rw [hShiftDerivF, fderiv_comp_add_right]
        exact hHess j hj _ (hTrans l x hx))
      hSupp hCenter hProfile
    dsimp only at h
    have hIntegrand (x : Position) :
        (1 - ε) * (rescaledKineticCoefficient *
          ∑ d, ‖fderiv ℝ (fun p ↦ H (p + y j)) x (EuclideanSpace.basisFun (Fin 3) ℝ d)‖ ^ 2) +
          V ‖x‖ / 2 * ‖H (x + y j) + F (x + y j)‖ ^ 2 =
        (1 - ε) * K (x + y j) + P j (x + y j) := by
      simp only [K, localScatteringKineticDensity, P, localScatteringPotentialDensity, ψ,
        fderiv_comp_add_right, add_sub_cancel_right]
    simp_rw [hIntegrand] at h
    rw [integral_add_right_ball (fun x ↦ (1 - ε) * K x + P j x)] at h
    rw [integral_add (hK.const_mul (1 - ε)).integrableOn (hP j).integrableOn,
      integral_const_mul] at h
    refine le_trans ?_ h
    apply sub_le_sub_left
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (le_of_eq (by ring))) (div_nonneg hε' hε.1.le)
    calc
      (M₁ j * r₀) ^ 2 * (∫ x in ball (0 : Position) l, V ‖x‖ / 2) ≤ (M₁ j * r₀) ^ 2 * q :=
        mul_le_mul_of_nonneg_left hMass (sq_nonneg _)
      _ = _ := by ring
  have hSum := Finset.sum_le_sum hLocal
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
  refine hSum.trans ?_
  have hCard (x : Position) : (J.filter fun j ↦ x ∈ ball (y j) l).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j hj k hk ↦ ?_
    by_contra hjk
    have hj' := Finset.mem_filter.mp hj
    have hk' := Finset.mem_filter.mp hk
    have hkd : k ∈ s := (Finset.mem_filter.mp hk'.1).1
    exact Set.disjoint_left.mp (disjoint_ball_of_mem_isolatedScatteringPartners hj'.1 hkd hjk) hj'.2 hk'.2
  have hKsum := sum_setIntegral_le_of_card_overlap J (fun j ↦ ball (y j) l)
    (fun _ ↦ measurableSet_ball) K hK hK₀ 1 hCard
  have hPsum : (∑ j ∈ J, ∫ x in ball (y j) l, P j x) ≤ ∑ j ∈ s, ∫ x, P j x :=
    (Finset.sum_le_sum fun j _ ↦ setIntegral_le_integral (hP j) (Eventually.of_forall (hP₀ j))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ ↦ integral_nonneg (hP₀ j)))
  exact add_le_add (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_one, one_mul] using hKsum) hε') hPsum

end
end BoseEinstein
