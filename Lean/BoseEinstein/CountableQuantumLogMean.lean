import BoseEinstein.LocalQuantumMeasurementEntropy
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Logarithmic means of summable spectral overlap weights
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private def shiftedLog (a t : ℝ) : ℝ := Real.log (a + t) - Real.log (1 + t)

private theorem shiftedLog_bound {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    |shiftedLog a t| ≤ |Real.log a| := by
  have hD : 0 < 1 + t := by positivity
  have hN : 0 < a + t := by positivity
  rw [shiftedLog, ← Real.log_div hN.ne' hD.ne']
  have hRat : 0 < (a + t) / (1 + t) := div_pos hN hD
  by_cases h : a ≤ 1
  · have h1 : (a + t) / (1 + t) ≤ 1 := (div_le_iff₀ hD).2 (by linarith)
    have h2 : a ≤ (a + t) / (1 + t) := (le_div_iff₀ hD).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr h) ht])
    rw [abs_of_nonpos (Real.log_nonpos hRat.le h1), abs_of_nonpos (Real.log_nonpos ha.le h)]
    exact neg_le_neg (Real.log_le_log ha h2)
  · have h' : 1 ≤ a := le_of_not_ge h
    have h1 : 1 ≤ (a + t) / (1 + t) := (le_div_iff₀ hD).2 (by linarith)
    have h2 : (a + t) / (1 + t) ≤ a := (div_le_iff₀ hD).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr h') ht])
    rw [abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (Real.log_nonneg h')]
    exact Real.log_le_log hRat h2

private theorem tendsto_shiftedLog_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (shiftedLog a) atTop (𝓝 0) := by
  have hDen : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop := tendsto_atTop_mono
    (fun _ ↦ le_add_of_nonneg_left zero_le_one) tendsto_id
  have hRat : Tendsto (fun t : ℝ ↦ 1 + (a - 1) / (1 + t)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := a - 1)).div_atTop hDen)
  have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hRat
  rw [Real.log_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hD : 0 < 1 + t := by positivity
  have hN : 0 < a + t := by positivity
  have he : 1 + (a - 1) / (1 + t) = (a + t) / (1 + t) := by field_simp; ring
  exact (congrArg Real.log he).trans (Real.log_div hN.ne' hD.ne')

private theorem continuousAt_shiftedLog_zero {a : ℝ} (ha : 0 < a) :
    ContinuousAt (shiftedLog a) 0 := by
  unfold shiftedLog
  exact ((Real.continuousAt_log (by simpa using ha.ne')).comp
    (continuousAt_const.add continuousAt_id)).sub ((Real.continuousAt_log (by simp)).comp
    (continuousAt_const.add continuousAt_id))

variable {I : Type*}

private theorem norm_mul_shiftedLog_le (w a : I → ℝ)
    (ha : ∀ i, 0 < a i) (i : I) {t : ℝ} (ht : 0 ≤ t) :
    ‖w i * shiftedLog (a i) t‖ ≤ ‖w i * Real.log (a i)‖ := by
  rw [norm_mul, norm_mul, Real.norm_eq_abs (shiftedLog _ _), Real.norm_eq_abs (Real.log _)]
  exact mul_le_mul_of_nonneg_left (shiftedLog_bound (ha i) ht) (norm_nonneg _)

private theorem tendsto_tsum_shiftedLog_atTop (w a : I → ℝ)
    (ha : ∀ i, 0 < a i) (hLog : Summable (fun i ↦ w i * Real.log (a i))) :
    Tendsto (fun t ↦ ∑' i, w i * shiftedLog (a i) t) atTop (𝓝 0) := by
  have h k : Tendsto (fun t ↦ w k * shiftedLog (a k) t) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_shiftedLog_atTop (ha k)).const_mul (w k)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hLog.norm h
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht i ↦ norm_mul_shiftedLog_le w a ha i ht)

private theorem tendsto_tsum_shiftedLog_zero (w a : I → ℝ)
    (ha : ∀ i, 0 < a i) (hLog : Summable (fun i ↦ w i * Real.log (a i))) :
    Tendsto (fun t ↦ ∑' i, w i * shiftedLog (a i) t) (𝓝[>] 0)
      (𝓝 (∑' i, w i * Real.log (a i))) := by
  have h k : Tendsto (fun t ↦ w k * shiftedLog (a k) t) (𝓝[>] 0) (𝓝 (w k * Real.log (a k))) := by
    have hAt : ContinuousWithinAt (shiftedLog (a k)) (Set.Ioi 0) 0 :=
      (continuousAt_shiftedLog_zero (ha k)).continuousWithinAt
    simpa only [shiftedLog, add_zero, Real.log_one, sub_zero] using
      hAt.tendsto.const_mul (w k)
  have hPos : ∀ᶠ t in (𝓝[>] (0 : ℝ)), 0 < t := self_mem_nhdsWithin
  exact tendsto_tsum_of_dominated_convergence hLog.norm h
    (hPos.mono (fun _ ht i ↦ norm_mul_shiftedLog_le w a ha i ht.le))

private theorem hasDerivAt_tsum_shiftedLog (w a : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 < a i) (hW : Summable w) (hLog : Summable (fun i ↦ w i * Real.log (a i)))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ ∑' i, w i * shiftedLog (a i) t)
      ((∑' i, w i / (a i + t)) - (∑' i, w i) / (1 + t)) t := by
  have hTd : 0 < t / 2 := by positivity
  let d (i : I) (t : ℝ) := w i / (a i + t) - w i / (1 + t)
  have hDeriv (i : I) (x : ℝ) (hx : x ∈ Set.Ioi (t / 2)) :
      HasDerivAt (fun x ↦ w i * shiftedLog (a i) x) (d i x) x := by
    have hx₀ : 0 < x := hTd.trans hx
    have hA : 0 < a i + x := add_pos (ha i) hx₀
    have hB : 0 < 1 + x := by positivity
    simpa only [Function.comp_def, Pi.sub_apply, shiftedLog, mul_one, mul_sub, div_eq_mul_inv, d] using
      ((((Real.hasDerivAt_log hA.ne').comp x ((hasDerivAt_id x).const_add (a i))).sub
        ((Real.hasDerivAt_log hB.ne').comp x ((hasDerivAt_id x).const_add 1))).const_mul (w i))
  have hBound (i : I) (x : ℝ) (hx : x ∈ Set.Ioi (t / 2)) :
      ‖d i x‖ ≤ w i * (4 / t) := by
    have hx₀ : 0 < x := hTd.trans hx
    have hI (b : ℝ) (hb : 0 < b) : 0 ≤ w i / (b + x) ∧ w i / (b + x) ≤ w i / (t / 2) :=
      ⟨div_nonneg (hw i) (add_pos hb hx₀).le,
        div_le_div_of_nonneg_left (hw i) hTd (le_add_of_nonneg_left hb.le |> (show t / 2 ≤ x from hx.le).trans)⟩
    have hA := hI (a i) (ha i)
    have hB := hI 1 zero_lt_one
    have hEq : w i * (4 / t) = w i / (t / 2) + w i / (t / 2) := by
      field_simp [ht.ne']
      ring
    rw [Real.norm_eq_abs, hEq]
    exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg hA.1).trans_le hA.2)
      ((abs_of_nonneg hB.1).trans_le hB.2))
  have hSum : Summable (fun i ↦ w i * shiftedLog (a i) t) :=
    hLog.norm.of_norm_bounded (fun i ↦ norm_mul_shiftedLog_le w a ha i ht.le)
  have ht' : t ∈ Set.Ioi (t / 2) := by simpa only [Set.mem_Ioi] using half_lt_self ht
  have H := hasDerivAt_tsum_of_isPreconnected (hW.mul_right (4 / t)) isOpen_Ioi
    (convex_Ioi (t / 2)).isPreconnected hDeriv hBound ht' hSum ht'
  have hSumA : Summable (fun i ↦ w i / (a i + t)) := by
    refine (hW.div_const t).of_nonneg_of_le (fun i ↦ div_nonneg (hw i) (add_pos (ha i) ht).le) ?_
    exact fun i ↦ div_le_div_of_nonneg_left (hw i) ht (le_add_of_nonneg_left (ha i).le)
  have hD : (∑' i, d i t) = (∑' i, w i / (a i + t)) - (∑' i, w i) / (1 + t) := by
    dsimp only [d]
    rw [hSumA.tsum_sub (hW.div_const (1 + t)), tsum_div_const]
  rwa [hD] at H

/-- Summable spectral overlap weights admit the same resolvent comparison
as finite ones. The logarithmic moment on the countable side is assumed
absolutely summable, as it is for finite thermal energy and entropy. -/
theorem log_mean_ge_of_summable_resolvent_le {X : Type*} [Fintype X]
    (p : X → ℝ) (w : I → ℝ) (a : X → ℝ) (b : I → ℝ)
    (ha : ∀ x, 0 < a x) (hb : ∀ i, 0 < b i) (hw : ∀ i, 0 ≤ w i)
    (hW : Summable w) (hLog : Summable (fun i ↦ w i * Real.log (b i)))
    (hMass : (∑ x, p x) = ∑' i, w i)
    (hResolvent : ∀ t : ℝ, 0 < t → (∑ x, p x / (a x + t)) ≤ ∑' i, w i / (b i + t)) :
    (∑' i, w i * Real.log (b i)) ≤ ∑ x, p x * Real.log (a x) := by
  let C (t : ℝ) := ∑ x, p x * shiftedLog (a x) t
  let D (t : ℝ) := ∑' i, w i * shiftedLog (b i) t
  have hD (t : ℝ) (ht : 0 < t) := hasDerivAt_tsum_shiftedLog w b hw hb hW hLog ht
  have hC (t : ℝ) (ht : 0 < t) :
      HasDerivAt C ((∑ x, p x / (a x + t)) - (∑ x, p x) / (1 + t)) t := by
    have hDer (x : X) :
        HasDerivAt (fun t ↦ p x * shiftedLog (a x) t)
          (p x / (a x + t) - p x / (1 + t)) t := by
      have hA : 0 < a x + t := add_pos (ha x) ht
      have hB : 0 < 1 + t := by positivity
      simpa only [Function.comp_def, Pi.sub_apply, shiftedLog, mul_one, mul_sub, div_eq_mul_inv] using
        ((((Real.hasDerivAt_log hA.ne').comp t ((hasDerivAt_id t).const_add (a x))).sub
          ((Real.hasDerivAt_log hB.ne').comp t ((hasDerivAt_id t).const_add 1))).const_mul (p x))
    unfold C
    simpa only [Finset.sum_sub_distrib, Finset.sum_div] using
      (HasDerivAt.fun_sum (u := Finset.univ) (fun x _ ↦ hDer x))
  have hAnt : AntitoneOn (fun t ↦ C t - D t) (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht ↦ ((hC t ht).sub (hD t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hC t (interior_subset ht)).sub (hD t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : 0 < t := interior_subset ht
        change deriv (C - D) t ≤ 0
        rw [((hC t ht').sub (hD t ht')).deriv, hMass]
        linarith only [hResolvent t ht'])
  have hCInf : Tendsto C atTop (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun x _ ↦ (tendsto_shiftedLog_atTop (ha x)).const_mul (p x))
  have hInf := hCInf.sub (tendsto_tsum_shiftedLog_atTop w b hb hLog)
  rw [sub_zero] at hInf
  have hNonneg (t : ℝ) (ht : 0 < t) : 0 ≤ C t - D t := by
    apply le_of_tendsto hInf
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hAnt ht (ht.trans_le hs) hs
  have hC₀ : Tendsto C (𝓝[>] 0) (𝓝 (∑ x, p x * Real.log (a x))) := by
    refine tendsto_finsetSum Finset.univ (fun x _ ↦ ?_)
    have hAt : ContinuousWithinAt (shiftedLog (a x)) (Set.Ioi 0) 0 :=
      (continuousAt_shiftedLog_zero (ha x)).continuousWithinAt
    simpa only [shiftedLog, add_zero, Real.log_one, sub_zero] using
      hAt.tendsto.const_mul (p x)
  have h₀ := hC₀.sub (tendsto_tsum_shiftedLog_zero w b hb hLog)
  have hPos : ∀ᶠ t in (𝓝[>] (0 : ℝ)), 0 < t := self_mem_nhdsWithin
  exact sub_nonneg.1 (ge_of_tendsto h₀ (hPos.mono hNonneg))

end
end BoseEinstein
