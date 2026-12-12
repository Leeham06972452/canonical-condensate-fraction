import BoseEinstein.EntropyTail
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Probability entropy bounds used for half-period increments

An integrable upper envelope for the log likelihood bounds the entropy.
For a joint law with equal marginals, testing the entropy with sums
of shifted marginal log likelihoods gives the product comparison.
-/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory
open scoped ENNReal

noncomputable section

theorem klDiv_le_of_llr_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hAc : μ ≪ ν)
    {F : α → ℝ} (hF : Integrable F μ) (h : ∀ᵐ x ∂μ, llr μ ν x ≤ F x) :
    klDiv μ ν ≤ ENNReal.ofReal (∫ x, F x ∂μ) := by
  have he : Integrable (fun x ↦ Real.exp (-llr μ ν x)) μ :=
    (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ)).congr (exp_neg_llr hAc).symm
  have hI : Integrable (llr μ ν) μ := by
    refine (hF.norm.add he).mono' (measurable_llr μ ν).aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    change |llr μ ν x| ≤ |F x| + Real.exp (-llr μ ν x)
    by_cases hl : 0 ≤ llr μ ν x
    · rw [abs_of_nonneg hl]
      linarith [le_abs_self (F x), Real.exp_pos (-llr μ ν x)]
    · rw [abs_of_neg (lt_of_not_ge hl)]
      linarith [abs_nonneg (F x), Real.add_one_le_exp (-llr μ ν x)]
  rw [klDiv_of_ac_of_integrable hAc hI, probReal_univ, probReal_univ, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal (integral_mono_ae hI hF h)

private theorem integrable_log_rnDeriv_add {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (hI : Integrable (llr μ ν) μ) :
    Integrable (fun x ↦ Real.log ((μ.rnDeriv ν x).toReal + ε)) μ := by
  let C := |Real.log ε| + Real.log (1 + ε)
  have hm : Measurable (fun x ↦ Real.log ((μ.rnDeriv ν x).toReal + ε)) :=
    ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.add_const _).log
  refine ((integrable_const C).add hI.norm).mono' hm.aestronglyMeasurable ?_
  refine Eventually.of_forall (fun x ↦ ?_)
  let r := (μ.rnDeriv ν x).toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have h₁ : Real.log ε ≤ Real.log (r + ε) :=
    Real.log_le_log hε (by linarith)
  have h₂ : Real.log (r + ε) ≤ Real.log (1 + ε) + |llr μ ν x| := by
    have hB : r + ε ≤ (1 + ε) * max 1 r := by
      calc
        _ ≤ max 1 r + ε * max 1 r :=
          add_le_add (le_max_right _ _) (le_mul_of_one_le_right hε.le (le_max_left _ _))
        _ = _ := by ring
    have hM : 0 < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
    have hh := Real.log_le_log (add_pos_of_nonneg_of_pos hr hε) hB
    rw [Real.log_mul (by positivity) hM.ne'] at hh
    refine hh.trans (add_le_add_right ?_ _)
    rcases le_total r 1 with ht | ht
    · rw [max_eq_left ht, Real.log_one]
      exact abs_nonneg _
    · rw [max_eq_right ht]
      exact le_abs_self _
  have hlog : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
  change |Real.log (r + ε)| ≤ C + |llr μ ν x|
  apply abs_le.mpr
  dsimp only [C]
  constructor <;> linarith [abs_nonneg (llr μ ν x), abs_nonneg (Real.log ε), neg_abs_le (Real.log ε)]

set_option maxHeartbeats 700000 in
/-- The sum of identical marginal entropies is at most the joint entropy
against the independent reference law. -/
theorem card_mul_klDiv_le_klDiv_pi_of_equal_marginals {ι α : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace α] (μ : Measure (ι → α)) (ρ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hm : ∀ i : ι, μ.map (Function.eval i) = ρ) :
    (Fintype.card ι : ℝ≥0∞) * klDiv ρ ν ≤ klDiv μ (Measure.pi fun _ : ι ↦ ν) := by
  classical
  let Q := Measure.pi (fun _ : ι ↦ ν)
  by_cases hInf : klDiv μ Q = ∞
  · rw [show Measure.pi (fun _ : ι ↦ ν) = Q from rfl, hInf]
    exact le_top
  let i₀ : ι := Classical.choice inferInstance
  have hPi := klDiv_map_le μ Q (measurable_pi_apply i₀)
  rw [hm i₀, (measurePreserving_eval (fun _ : ι ↦ ν) i₀).map_eq] at hPi
  have hF : klDiv ρ ν ≠ ∞ := ne_top_of_le_ne_top hInf hPi
  obtain ⟨hAc, hI⟩ := klDiv_ne_top_iff.mp hF
  let L := ((Fintype.card ι : ℕ) : ℝ) * (klDiv ρ ν).toReal
  let K := (klDiv μ Q).toReal
  have hBound (ε : ℝ) (hε : 0 < ε) :
      L ≤ K + (Fintype.card ι : ℝ) * Real.log (1 + ε) := by
    let r (x : α) := (ρ.rnDeriv ν x).toReal
    let g (x : α) := Real.log (r x + ε)
    let F (x : ι → α) := ∑ i, g (x i)
    have hg := integrable_log_rnDeriv_add hε hI
    have hM : Measurable g := ((Measure.measurable_rnDeriv ρ ν).ennreal_toReal.add_const _).log
    have hIg (i : ι) : Integrable (fun x : ι → α ↦ g (x i)) μ := by
      have h : Integrable g (μ.map (Function.eval i)) := by rwa [hm i]
      exact h.comp_measurable (measurable_pi_apply i)
    have hIF : Integrable F μ := integrable_finsetSum _ (fun i _ ↦ hIg i)
    have hr : Integrable r ν := Measure.integrable_toReal_rnDeriv
    have hExp (x : α) : Real.exp (g x) = r x + ε :=
      Real.exp_log (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)
    have hExpF (x : ι → α) : Real.exp (F x) = ∏ i, (r (x i) + ε) := by
      simp only [F, Real.exp_sum, hExp]
    have hIE : Integrable (fun x ↦ Real.exp (F x)) Q := by
      simp_rw [hExpF]
      exact Integrable.fintype_prod (μ := fun _ : ι ↦ ν) (f := fun _ ↦ fun x ↦ r x + ε)
        (fun _ ↦ hr.add (integrable_const _))
    have hQT : (∫ x, Real.exp (F x) ∂Q) = (1 + ε) ^ Fintype.card ι := by
      simp_rw [hExpF]
      change (∫ x : ι → α, ∏ i, (r (x i) + ε) ∂Measure.pi (fun _ : ι ↦ ν)) = _
      rw [integral_fintype_prod_eq_pow (fun x ↦ r x + ε), integral_add hr (integrable_const _)]
      dsimp only [r]
      rw [Measure.integral_toReal_rnDeriv hAc, probReal_univ]
      simp
    have hρg : (klDiv ρ ν).toReal ≤ ∫ x, g x ∂ρ := by
      rw [toReal_klDiv_of_measure_eq hAc (by simp)]
      apply integral_mono_ae hI hg
      filter_upwards [Measure.rnDeriv_pos hAc, hAc.ae_le (Measure.rnDeriv_lt_top ρ ν)] with x h₀ htop
      exact Real.log_le_log (ENNReal.toReal_pos h₀.ne' htop.ne) (le_add_of_nonneg_right hε.le)
    have hμg : (∫ x, F x ∂μ) = (Fintype.card ι : ℝ) * ∫ x, g x ∂ρ := by
      unfold F
      rw [integral_finsetSum _ (fun i _ ↦ hIg i)]
      have heq (i : ι) : (∫ x : ι → α, g (x i) ∂μ) = ∫ x, g x ∂ρ := by
        have hx : AEStronglyMeasurable g (μ.map (Function.eval i)) := hM.aestronglyMeasurable
        rw [← integral_map (measurable_pi_apply i).aemeasurable hx, hm i]
      simp only [heq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    calc
      L ≤ (Fintype.card ι : ℝ) * ∫ x, g x ∂ρ := mul_le_mul_of_nonneg_left hρg (by positivity)
      _ = ∫ x, F x ∂μ := hμg.symm
      _ ≤ K + Real.log (∫ x, Real.exp (F x) ∂Q) := integral_le_klDiv_add_logExp μ Q hIF hIE hInf
      _ = _ := by rw [hQT, Real.log_pow]
  have hL : L ≤ K := by
    by_contra! h
    let n : ℝ := Fintype.card ι
    have hn : 0 < n := by
      dsimp only [n]
      exact_mod_cast (Fintype.card_pos (α := ι))
    let a := (L - K) / (2 * n)
    have ha : 0 < a := div_pos (by linarith) (by positivity)
    have hε : 0 < Real.exp a - 1 := by
      have hh := Real.exp_lt_exp.mpr ha
      rwa [Real.exp_zero, ← sub_pos] at hh
    have hB := hBound (Real.exp a - 1) hε
    rw [show 1 + (Real.exp a - 1) = Real.exp a by ring, Real.log_exp] at hB
    have he : n * a = (L - K) / 2 := by dsimp only [a]; field_simp
    change L ≤ K + n * a at hB
    linarith
  calc
    _ = ENNReal.ofReal L := by
      unfold L
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hF]
    _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal hL
    _ = _ := ENNReal.ofReal_toReal hInf

end
end BoseEinstein
