import BoseEinstein.FreePathCoverTail
import BoseEinstein.EntropyExitCount
import OAI.Analysis.HardSphere.PathBounds.ExpNatTail

/-!
# Entropy transfer for the minimal path cover

Independent short pieces give an exponential moment for the full covering
count. Its logarithm grows at most linearly in the duration divided by
the squared covering radius.
-/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private def pathCoverWeight (R : ℝ) (hR : 0 < R) (ω : HalfIncrementPath) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (pathCoverCount R hR ω : ℝ))

private theorem measurable_pathCoverWeight {R : ℝ} (hR : 0 < R) : Measurable (pathCoverWeight R hR) :=
  (measurable_of_countable (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (n : ℝ)))).comp (measurable_pathCoverCount hR)

private theorem freeHalfIncrementLaw_pathCoverMoment_add {s t R : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hR : 0 < R) :
    (∫⁻ w, pathCoverWeight R hR w ∂freeHalfIncrementLaw (s+t)) ≤
      (∫⁻ w, pathCoverWeight R hR w ∂freeHalfIncrementLaw s) *
        (∫⁻ w, pathCoverWeight R hR w ∂freeHalfIncrementLaw t) := by
  let u := splitTime s t hs ht
  let U := splitIncrementPath u
  let F (p : HalfIncrementPath × HalfIncrementPath) :=
    pathCoverWeight R hR p.1 * pathCoverWeight R hR p.2
  have hF : Measurable F := ((measurable_pathCoverWeight hR).comp measurable_fst).mul
    ((measurable_pathCoverWeight hR).comp measurable_snd)
  have hU := measurePreserving_splitIncrementPath hs ht
  calc
    _ ≤ ∫⁻ w, F (U w) ∂freeHalfIncrementLaw (s+t) := by
      apply lintegral_mono
      intro w
      have h := pathCoverCount_split_le hR w u (splitTime_pos s t hs ht) (splitTime_lt_one s t hs ht)
      dsimp only [F, pathCoverWeight]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast h))
    _ = ∫⁻ p, F p ∂(freeHalfIncrementLaw s).prod (freeHalfIncrementLaw t) := hU.lintegral_comp hF
    _ = _ := lintegral_prod_mul (measurable_pathCoverWeight hR).aemeasurable
      (measurable_pathCoverWeight hR).aemeasurable

private theorem freeHalfIncrementLaw_pathCoverMoment_blocks {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (B : ℝ≥0∞) (hB : (∫⁻ w, pathCoverWeight R hR w ∂freeHalfIncrementLaw t) ≤ B) :
    ∀ k : ℕ, 0 < k → (∫⁻ w, pathCoverWeight R hR w ∂freeHalfIncrementLaw ((k:ℝ)*t)) ≤ B^k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa only [Nat.cast_one, one_mul, pow_one] using hB
  | succ k hk ih =>
    have hp : 0 < (k:ℝ)*t := mul_pos (by exact_mod_cast hk) ht
    have h := (freeHalfIncrementLaw_pathCoverMoment_add hp ht hR).trans (mul_le_mul' ih hB)
    have he : (k:ℝ)*t + t = (↑(k+1) : ℝ)*t := by push_cast; ring
    rw [he, ← pow_succ] at h
    exact h

private theorem freeHalfIncrementLaw_pathCoverMoment_small {c t R : ℝ}
    (ht : 0 < t) (hR : 0 < R) (hSmall : t ≤ c/24*R^2)
    {M : ℝ≥0∞} (hTail : ∀ A : ℝ, 0 ≤ A →
      wiener {w | A ≤ ‖w‖} ≤ M * ENNReal.ofReal (Real.exp (-c*A^2))) :
    (∫⁻ w, pathCoverWeight R hR w ∂freeHalfIncrementLaw t) ≤ FreeVisits.expTailBound 1 1 (3*M) := by
  have h := FreeVisits.lintegral_exp_nat_le (freeHalfIncrementLaw t) (pathCoverCount R hR)
    (measurable_pathCoverCount hR) 1 Nat.one_pos (η := 1) zero_le_one (3*M)
  have hb (k : ℕ) (hk : 0 < k) : freeHalfIncrementLaw t {w | 1*k < pathCoverCount R hR w} ≤
      (k:ℝ≥0∞)*(3*M)*ENNReal.ofReal (Real.exp (-(1*((1:ℕ):ℝ)+2)*(k:ℝ))) := by
    simp only [one_mul, Nat.cast_one, show (1 + 2 : ℝ) = 3 by norm_num]
    refine (freeHalfIncrementLaw_pathCoverCount_tail ht hR k hk hTail).trans ?_
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h : 3 ≤ c*R^2/(8*t) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    calc
      _ = -(c*R^2/(8*t)) * (k:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _)
  simpa only [pathCoverWeight, one_mul] using h hb

set_option maxHeartbeats 650000 in
/-- Geometric tail with a prefactor exponential in the number of diffusive
time blocks. All constants are independent of duration and covering radius. -/
theorem exists_freeHalfIncrementLaw_pathCoverCount_geometric_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ {t R : ℝ} (_ht : 0 < t) (hR : 0 < R) (m : ℕ),
      freeHalfIncrementLaw t {w | m ≤ pathCoverCount R hR w} ≤
        ENNReal.ofReal (Real.exp (C*(1 + t/R^2)) * Real.exp (-1)^m) := by
  obtain ⟨c, M, hc, hM, hTail⟩ := wiener_norm_gaussian_tail
  let τ := c / 24
  have hτ : 0 < τ := div_pos hc (by norm_num)
  let B := FreeVisits.expTailBound 1 1 (3*M)
  have hB : B ≠ ∞ := FreeVisits.expTailBound_ne_top _ _ (ENNReal.mul_ne_top (by simp) hM.ne)
  have hB₁ : 1 ≤ B := by
    change (1:ℝ≥0∞) ≤ 1 + _
    exact le_self_add
  have hBR : 1 ≤ B.toReal := by simpa using ENNReal.toReal_mono hB hB₁
  have hlog : 0 ≤ Real.log B.toReal := Real.log_nonneg hBR
  let C := (1 + τ⁻¹) * (1 + Real.log B.toReal)
  have hC : 0 < C := mul_pos (by positivity) (by linarith)
  refine ⟨C, hC, fun {t R} ht hR m ↦ ?_⟩
  let x := t/(τ*R^2)
  let k := ⌈x⌉₊
  have hx : 0 < x := div_pos ht (by positivity)
  have hk : 0 < k := (Nat.one_le_ceil_iff.mpr hx)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hτR : 0 < τ*R^2 := by positivity
  have htime : t/(k:ℝ) ≤ τ*R^2 := by
    have h := (div_le_iff₀ hτR).mp (Nat.le_ceil x)
    exact (div_le_iff₀ hk').mpr (by linarith)
  have hp := div_pos ht hk'
  have hSmall := freeHalfIncrementLaw_pathCoverMoment_small hp hR htime hTail
  have hMoment := freeHalfIncrementLaw_pathCoverMoment_blocks hp hR B hSmall k hk
  rw [mul_div_cancel₀ t hk'.ne'] at hMoment
  have hkBound : (k:ℝ) ≤ (1 + τ⁻¹)*(1 + t/R^2) := by
    calc
      _ ≤ x + 1 := (Nat.ceil_lt_add_one hx.le).le
      _ = 1 + τ⁻¹ * (t/R^2) := by dsimp only [x]; field_simp; ring
      _ ≤ _ := by nlinarith [inv_nonneg.mpr hτ.le, div_nonneg ht.le (sq_nonneg R)]
  have hLogBound : (k:ℝ)*Real.log B.toReal ≤ C*(1 + t/R^2) := by
    calc
      _ ≤ (k:ℝ)*(1 + Real.log B.toReal) := mul_le_mul_of_nonneg_left (by linarith) hk'.le
      _ ≤ ((1 + τ⁻¹)*(1 + t/R^2)) * (1 + Real.log B.toReal) :=
        mul_le_mul_of_nonneg_right hkBound (by linarith)
      _ = _ := by unfold C; ring
  let d := ENNReal.ofReal (Real.exp (m:ℝ))
  let W := pathCoverWeight R hR
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hMarkov := meas_ge_le_lintegral_div (μ := freeHalfIncrementLaw t)
    (measurable_pathCoverWeight hR).aemeasurable hd ENNReal.ofReal_ne_top
  have hSet : {w | m ≤ pathCoverCount R hR w} ⊆ {w | d ≤ W w} := by
    intro w hw
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast hw))
  calc
    _ ≤ freeHalfIncrementLaw t {w | d ≤ W w} := measure_mono hSet
    _ ≤ (∫⁻ w, W w ∂freeHalfIncrementLaw t) / d := hMarkov
    _ ≤ B^k / d := by gcongr
    _ = ENNReal.ofReal (Real.exp ((k:ℝ)*Real.log B.toReal) * Real.exp (-1)^m) := by
      have hBpow : B^k = ENNReal.ofReal (Real.exp ((k:ℝ)*Real.log B.toReal)) := by
        rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hBR),
          ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB]
      rw [hBpow, ← ENNReal.ofReal_div_of_pos (Real.exp_pos (m:ℝ))]
      rw [← Real.exp_nat_mul, show (m:ℝ)*(-1) = -(m:ℝ) by ring, Real.exp_neg, div_eq_mul_inv]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hLogBound) (pow_nonneg (Real.exp_nonneg _) _))

/-- Every law of finite entropy relative to free motion has a first-moment
covering bound, with the usual diffusive scaling. -/
theorem exists_lintegral_pathCoverCount_le_of_klDiv_ne_top :
    ∃ C : ℝ, 0 < C ∧ ∀ {t R : ℝ} (_ht : 0 < t) (hR : 0 < R)
      (μ : Measure HalfIncrementPath) [IsProbabilityMeasure μ],
      klDiv μ (freeHalfIncrementLaw t) ≠ ∞ →
        (∫⁻ w, ENNReal.ofReal (pathCoverCount R hR w : ℝ) ∂μ) ≤
          ENNReal.ofReal (2*(klDiv μ (freeHalfIncrementLaw t)).toReal + C*(1 + t/R^2)) := by
  obtain ⟨A, hA, hTail⟩ := exists_freeHalfIncrementLaw_pathCoverCount_geometric_tail
  let r := Real.exp (1/2) * Real.exp (-1)
  have hr : r < 1 := by
    rw [show r = Real.exp (-1/2) by unfold r; rw [← Real.exp_add]; congr 1; norm_num]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hr₀ : 0 ≤ r := by dsimp only [r]; positivity
  have hlog : 0 ≤ -Real.log (1-r) := by
    have h := Real.log_nonpos (sub_pos.mpr hr).le (by linarith : 1-r ≤ 1)
    linarith
  let C := 2*(A - Real.log (1-r))
  have hC : 0 < C := by unfold C; linarith
  refine ⟨C, hC, fun {t R} ht hR μ _ hKL ↦ ?_⟩
  have h := lintegral_natCount_le_of_geometric_tail μ (freeHalfIncrementLaw t) (measurable_pathCoverCount hR)
    (A := A*(1+t/R^2)) (q := Real.exp (-1)) (θ := 1/2)
    (Real.exp_nonneg _) (by norm_num) hr (hTail ht hR) hKL
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hx : 0 ≤ t/R^2 := by positivity
  change ((klDiv μ (freeHalfIncrementLaw t)).toReal + A*(1+t/R^2) - Real.log (1-r)) / (1/2) ≤ _
  unfold C
  nlinarith only [mul_nonneg hlog hx]

end
end BoseEinstein
