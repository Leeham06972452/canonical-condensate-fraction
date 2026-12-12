import BoseEinstein.CanonicalMarkedJointIrregularity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Small-`u` joint irregularity with any fixed exponential base -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

private theorem tendsto_goodSiteMeshGaussian {t a b k : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hb : 0 < b) (hk : 0 < k) :
    Tendsto (fun u : ℝ ↦ (⌊t / u ^ a⌋₊ : ℝ) * Real.exp (-k * u ^ (-b))) (𝓝[>] 0) (𝓝 0) := by
  have hInfinity := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hb)
  have hLimit : Tendsto (fun u : ℝ ↦ t * ((u ^ (-b)) ^ (a / b) * Real.exp (-k * u ^ (-b))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / b) k hk).comp hInfinity).const_mul t
  refine squeeze_zero' (.of_forall (fun _ ↦ by positivity)) ?_ hLimit
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with u hu
  have hu' : 0 < u := hu
  have hPower : (u ^ (-b)) ^ (a / b) = (u ^ a)⁻¹ := by
    rw [← Real.rpow_mul hu'.le, ← Real.rpow_neg hu'.le]
    congr 1
    field_simp
  rw [hPower, ← mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Real.exp_nonneg _)

theorem tendsto_goodSiteIrregularWienerBound_toReal_zero {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    {N : ℝ≥0∞} (hN : N ≠ ∞) :
    Tendsto (fun u : ℝ ↦ (goodSiteIrregularWienerBound t u c N).toReal) (𝓝[>] 0) (𝓝 0) := by
  have h₀ := tendsto_goodSiteMeshGaussian ht (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 8) (div_pos hc (by norm_num : (0 : ℝ) < 1036800))
  have h₁ := tendsto_goodSiteMeshGaussian ht (by norm_num : (0 : ℝ) < 7 / 4)
    (by norm_num : (0 : ℝ) < 3 / 20) (div_pos hc (by norm_num : (0 : ℝ) < 10368))
  have hSum := ((h₀.const_mul (3 * N.toReal)).add (h₁.const_mul (3 * N.toReal)))
  simp only [mul_zero, add_zero] at hSum
  apply hSum.congr
  intro u
  have hFinite (j : Bool) (x : ℝ) :
      (⌊t / goodSiteOscillationTime u j⌋₊ : ℝ≥0∞) * (3 * N * ENNReal.ofReal (Real.exp x)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) hN) ENNReal.ofReal_ne_top)
  unfold goodSiteIrregularWienerBound
  rw [ENNReal.toReal_add (hFinite false _) (hFinite true _)]
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.exp_nonneg _), goodSiteOscillationTime]
  rw [show -c * (u ^ (-(1 / 8) : ℝ) / 1036800) = -(c / 1036800) * u ^ (-(1 / 8) : ℝ) from by ring,
    show -c * (u ^ (-(3 / 20) : ℝ) / 10368) = -(c / 10368) * u ^ (-(3 / 20) : ℝ) from by ring]
  ring

private theorem tendsto_goodSiteOscillationTime_zero (j : Bool) :
    Tendsto (fun u : ℝ ↦ goodSiteOscillationTime u j) (𝓝[>] 0) (𝓝 0) := by
  cases j
  · have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt (x := (0 : ℝ))
    simpa only [ContinuousAt, goodSiteOscillationTime, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
      (h.tendsto.mono_left nhdsWithin_le_nhds)
  · have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 7 / 4)).continuousAt (x := (0 : ℝ))
    simpa only [ContinuousAt, goodSiteOscillationTime, Real.zero_rpow (by norm_num : (7 / 4 : ℝ) ≠ 0)] using
      (h.tendsto.mono_left nhdsWithin_le_nhds)

private theorem tendsto_goodSiteOscillationCutoff_zero (j : Bool) :
    Tendsto (fun u : ℝ ↦ goodSiteOscillationCutoff u j) (𝓝[>] 0) (𝓝 0) := by
  cases j
  · have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 16)).continuousAt (x := (0 : ℝ))
    simpa only [goodSiteOscillationCutoff, Real.zero_rpow (by norm_num : (1 / 16 : ℝ) ≠ 0), zero_div] using
      (h.tendsto.mono_left nhdsWithin_le_nhds).div_const 10
  · have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 5)).continuousAt (x := (0 : ℝ))
    simpa only [goodSiteOscillationCutoff, Real.zero_rpow (by norm_num : (4 / 5 : ℝ) ≠ 0)] using
      (h.tendsto.mono_left nhdsWithin_le_nhds)

/-- For every fixed positive temperature, fixed test radius and mesh
overlap scale, the probability of all sites seeing an actual irregular
piece has an arbitrarily small exponential base as `u` tends to zero.
The smallness threshold is uniform in the box and site list. -/
theorem eventually_uniform_canonicalMarkedHardSphere_liftIrregularVisits_exp_tail
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1)
    (q : ℕ) {R rate : ℝ} (hR : 0 ≤ R) (hRate : 0 < rate) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D * b.volume → ∀ (α : Icc (0 : ℝ) 1) {m : ℕ}, 0 < m →
      ∀ (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus b.side),
      S.Nonempty → (∀ i ∈ S, center i ∈ torusMeshCell b.side i) →
      2 * (R + 3) < (q : ℝ) * torusMeshWidth b.side m →
      canonicalMarkedLoopMeasure b (.hardSphere a) T α (canonicalMarkedAllLiftIrregularVisits b T S center R u) ≤
        ENNReal.ofReal (Real.exp (-rate * (S.card : ℝ))) := by
  let d := (2 * q + 1) ^ 3
  have hd : 0 < (d : ℝ) := by positivity
  let η := 2 * (d : ℝ) * (rate + 2)
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  obtain ⟨c, hc, N, hN, A, hA, hBound⟩ :=
    exists_uniform_canonicalMarkedHardSphere_liftIrregularVisits_le a T hD hDilute hη
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  let V := A * (4 * Real.pi * (R + 3) ^ 3)
  have hW := tendsto_goodSiteIrregularWienerBound_toReal_zero ht hc hN
  have hSqrt : Tendsto (fun u ↦ V * ((goodSiteIrregularWienerBound t u c N) ^ (1 / 2 : ℝ)).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_zero, mul_zero, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hW).const_mul V
  have hSmall := (tendsto_order.1 hSqrt).2 1 zero_lt_one
  have hT₀ := (tendsto_order.1 (tendsto_goodSiteOscillationTime_zero false)).2 t ht
  have hT₁ := (tendsto_order.1 (tendsto_goodSiteOscillationTime_zero true)).2 t ht
  have hC₀ := (tendsto_order.1 (tendsto_goodSiteOscillationCutoff_zero false)).2 (1 / 2) (by norm_num)
  have hC₁ := (tendsto_order.1 (tendsto_goodSiteOscillationCutoff_zero true)).2 (1 / 2) (by norm_num)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hSmall, hT₀, hT₁, hC₀, hC₁] with
    u hu huSmall huT₀ huT₁ huC₀ huC₁
  intro b haL hL hDensity α m hm S center hNonempty hHome hRadius
  have hTime (j : Bool) : goodSiteOscillationTime u j ≤ t := by cases j; exact huT₀.le; exact huT₁.le
  have hCutoff (j : Bool) : goodSiteOscillationCutoff u j < b.side.val / 2 := by
    have h : (1 : ℝ) / 2 ≤ b.side.val / 2 := by linarith
    cases j
    · exact huC₀.trans_le h
    · exact huC₁.trans_le h
  have hShift : η / (2 * (d : ℝ)) = rate + 2 := by
    dsimp only [η]
    field_simp
  have hSites : 1 ≤ (S.card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr hNonempty)
  refine (hBound b haL hL hDensity α hm S center hHome q hR hRadius hu hTime hCutoff).trans ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) from by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  change 2 * Real.exp ((S.card : ℝ) * (V * ((goodSiteIrregularWienerBound t u c N) ^ (1 / 2 : ℝ)).toReal -
    η / (2 * (d : ℝ)))) ≤ _
  rw [hShift]
  calc
    _ ≤ Real.exp (S.card : ℝ) * Real.exp ((S.card : ℝ) * (-rate - 1)) := by
      apply mul_le_mul (by linarith only [Real.add_one_le_exp (S.card : ℝ), hSites])
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [huSmall]) (by positivity)))
        (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end BoseEinstein
