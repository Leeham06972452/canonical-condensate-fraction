import BoseEinstein.TerminalCoherentCount
import BoseEinstein.CoherentPoissonPositionMixture
import Mathlib.Data.Nat.Factorial.Cast

/-!
# Terminal counts in the coherent position mixture

Total particle number in the coherent mixture restricted to a window is its
sector index. The constant tests in the first two factorial moment measures
give its first moment and its second factorial moment.
-/

namespace BoseEinstein

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

noncomputable section

variable {A : Type*} [MeasurableSpace A]
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [BorelSpace E] in
private theorem lintegral_coherentPositionMixture_descFactorial (ρ : Measure A)
    (ν : Measure E) [SigmaFinite ν] {φ : A → E → ℂ}
    (hφ : Measurable (fun q : A × E ↦ φ q.1 q.2))
    (hφ₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) ν) (k : ℕ) :
    (∫⁻ z, (↑(z.1.descFactorial k) : ℝ≥0∞) ∂coherentPositionMixture ρ ν φ) =
      ∫⁻ a, (coherentIntensity ν (φ a) univ) ^ k ∂ρ := by
  classical
  have h := coherentPositionMixture_factorial ρ ν hφ hφ₂ k
    (F := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  have hMass (a : A) : (Measure.pi fun _ : Fin k ↦ coherentIntensity ν (φ a)) univ =
      (coherentIntensity ν (φ a) univ) ^ k := by
    let : IsFiniteMeasure (coherentIntensity ν (φ a)) :=
      isFiniteMeasure_coherentIntensity ν (φ a) (hφ₂ a)
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simpa only [coherentPositionFactorialObservable, Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul, mul_one,
    lintegral_const, one_mul, hMass] using h

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
private theorem integrable_integral_of_lintegral_eq (P : Measure (CoherentPositionConfiguration E))
    {F : CoherentPositionConfiguration E → ℝ} (hF : Measurable F) (hF₀ : ∀ z, 0 ≤ F z)
    {a : ℝ} (ha : 0 ≤ a) (h : (∫⁻ z, ENNReal.ofReal (F z) ∂P) = ENNReal.ofReal a) :
    Integrable F P ∧ (∫ z, F z ∂P) = a := by
  have hI := (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable
    (ae_of_all _ hF₀)).mp (h.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hI, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hF₀) ha).mp ?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hF₀)).trans h

set_option maxHeartbeats 900000 in
/-- The first two factorial moments in the coherent mixture over one finite
window, calculated from the one- and two-point intensity moments. -/
theorem coherentPositionMixture_terminal_moments (ρ : Measure A) [IsProbabilityMeasure ρ]
    (μ : Measure E) {s : Set E} (hsf : μ s ≠ ∞)
    {φ : A → E → ℂ} (hφ : Measurable (fun q : A × E ↦ φ q.1 q.2))
    (hφ₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) (μ.restrict s))
    {d C : ℝ} {c : E → ℝ} (hc : Measurable c) (hBound : ∀ z, ‖c z‖ ≤ C)
    (hMean : ∀ x, Integrable (fun a ↦ ‖φ a x‖ ^ 2) ρ ∧
      (∫ a, ‖φ a x‖ ^ 2 ∂ρ) = d)
    (hPair : ∀ x y, Integrable (fun a ↦ ‖φ a x‖ ^ 2 * ‖φ a y‖ ^ 2) ρ ∧
      (∫ a, ‖φ a x‖ ^ 2 * ‖φ a y‖ ^ 2 ∂ρ) = d ^ 2 + c (x - y)) :
    let P := coherentPositionMixture ρ (μ.restrict s) φ
    (Integrable (fun z ↦ (z.1 : ℝ)) P ∧ (∫ z, (z.1 : ℝ) ∂P) = d * μ.real s) ∧
      (Integrable (fun z ↦ (z.1 : ℝ) * ((z.1 : ℝ) - 1)) P ∧
        (∫ z, (z.1 : ℝ) * ((z.1 : ℝ) - 1) ∂P) =
          (d * μ.real s) ^ 2 + ∫ x in s, ∫ y in s, c (x - y) ∂μ ∂μ) := by
  let ν := μ.restrict s
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using hsf.lt_top⟩
  let P := coherentPositionMixture ρ ν φ
  let L (a : A) := coherentIntensity ν (φ a) univ
  let W (a : A) (x : E) := ENNReal.ofReal (‖φ a x‖ ^ 2)
  let k (p : E × E) := c (p.1 - p.2)
  have hW : Measurable (fun q : A × E ↦ W q.1 q.2) := (hφ.norm.pow_const 2).ennreal_ofReal
  have hW_a (a : A) : Measurable (W a) := hW.comp (measurable_const.prodMk measurable_id)
  have hVol : ν.real univ = μ.real s := by simp [ν, Measure.real]
  have hL (a : A) : L a = ∫⁻ x, W a x ∂ν := by
    change coherentIntensity ν (φ a) univ = _
    rw [coherentIntensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hMean₀ : 0 ≤ d := by
    rw [← (hMean 0).2]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hPair₀ (p : E × E) : 0 ≤ d ^ 2 + k p := by
    change 0 ≤ d ^ 2 + c (p.1 - p.2)
    rw [← (hPair p.1 p.2).2]
    exact integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hF (n : ℕ) : Measurable (fun z : CoherentPositionConfiguration E ↦
      (z.1.descFactorial n : ℝ)) :=
    measurable_coherentPosition_of_sectors (fun j ↦ by
      change Measurable (fun _ : Fin j → E ↦ (j.descFactorial n : ℝ))
      exact measurable_const)
  have hCount₁ : (∫⁻ z, ENNReal.ofReal (z.1 : ℝ) ∂P) = ENNReal.ofReal (d * μ.real s) := by
    have hCount := lintegral_coherentPositionMixture_descFactorial ρ ν hφ hφ₂ 1
    simp only [Nat.descFactorial_one, pow_one] at hCount
    rw [show P = coherentPositionMixture ρ ν φ from rfl]
    simp only [ENNReal.ofReal_natCast, hCount]
    change (∫⁻ a, L a ∂ρ) = _
    simp_rw [hL]
    rw [lintegral_lintegral_swap hW.aemeasurable]
    calc
      _ = ∫⁻ _ : E, ENNReal.ofReal d ∂ν := by
        apply lintegral_congr
        intro x
        rw [← (hMean x).2, ofReal_integral_eq_lintegral_ofReal (hMean x).1
          (ae_of_all _ fun _ ↦ sq_nonneg _)]
      _ = _ := by
        rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top ν univ),
          ← ENNReal.ofReal_mul hMean₀]
        exact congrArg (fun v ↦ ENNReal.ofReal (d * v)) hVol
  have hCount₁' := integrable_integral_of_lintegral_eq P
    (by simpa only [Nat.descFactorial_one] using hF 1) (fun _ ↦ Nat.cast_nonneg _)
      (mul_nonneg hMean₀ measureReal_nonneg) hCount₁
  have hKi : Integrable k (ν.prod ν) := (integrable_const C).mono'
    (hc.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun p ↦ hBound (p.1 - p.2))
  have hK : Integrable (fun p ↦ d ^ 2 + k p) (ν.prod ν) :=
    (integrable_const (d ^ 2)).add hKi
  have hKval : (∫ p, d ^ 2 + k p ∂ν.prod ν) =
      (d * μ.real s) ^ 2 + ∫ x in s, ∫ y in s, c (x - y) ∂μ ∂μ := by
    have hv : (ν.prod ν).real univ = ν.real univ * ν.real univ := by
      simp only [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
    rw [integral_add (integrable_const (d ^ 2)) hKi, integral_const, smul_eq_mul, hv, hVol,
      integral_prod k hKi]
    change μ.real s * μ.real s * d ^ 2 + (∫ x in s, ∫ y in s, c (x - y) ∂μ ∂μ) = _
    ring
  have hCount₂ : (∫⁻ z, ENNReal.ofReal (z.1.descFactorial 2 : ℝ) ∂P) =
      ENNReal.ofReal (∫ p, d ^ 2 + k p ∂ν.prod ν) := by
    simp only [ENNReal.ofReal_natCast]
    rw [lintegral_coherentPositionMixture_descFactorial ρ ν hφ hφ₂ 2]
    have hSq (a : A) : L a ^ 2 = ∫⁻ p : E × E, W a p.1 * W a p.2 ∂ν.prod ν := by
      rw [lintegral_prod_mul (hW_a a).aemeasurable (hW_a a).aemeasurable, pow_two, hL]
    change (∫⁻ a, L a ^ 2 ∂ρ) = _
    simp_rw [hSq]
    have hMeas : Measurable (fun q : A × (E × E) ↦ W q.1 q.2.1 * W q.1 q.2.2) :=
      (hW.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (hW.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    rw [lintegral_lintegral_swap hMeas.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hK (ae_of_all _ hPair₀)]
    apply lintegral_congr
    intro p
    change _ = ENNReal.ofReal (d ^ 2 + c (p.1 - p.2))
    rw [← (hPair p.1 p.2).2, ofReal_integral_eq_lintegral_ofReal (hPair p.1 p.2).1
      (ae_of_all _ fun a ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply lintegral_congr
    intro a
    exact (ENNReal.ofReal_mul (sq_nonneg _)).symm
  have hCount₂' := integrable_integral_of_lintegral_eq P (hF 2) (fun _ ↦ Nat.cast_nonneg _)
    (integral_nonneg hPair₀) hCount₂
  rw [hKval] at hCount₂'
  exact ⟨hCount₁', by simpa only [Nat.cast_descFactorial_two] using hCount₂'⟩

/-- The mixed Poisson counts on terminal windows concentrate at the one-point
intensity when the intensity covariance is bounded and decays at infinity. -/
theorem tendsto_terminalCoherentCount {ι : Type*} {l : Filter ι}
    (ρ : Measure A) [IsProbabilityMeasure ρ]
    (μ : Measure E) [IsAddLeftInvariant μ] [IsNegInvariant μ] [IsLocallyFiniteMeasure μ]
    (s : ι → Set E) (hsf : ∀ i, μ (s i) ≠ ∞)
    (hVolume : Tendsto (fun i ↦ μ.real (s i)) l atTop)
    {φ : A → E → ℂ} (hφ : Measurable (fun q : A × E ↦ φ q.1 q.2))
    (hφ₂ : ∀ i a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) (μ.restrict (s i)))
    {d C : ℝ} {c : E → ℝ} (hc : Measurable c) (hC : 0 ≤ C)
    (hBound : ∀ z, ‖c z‖ ≤ C) (hDecay : Tendsto c (cocompact E) (𝓝 0))
    (hMean : ∀ x, Integrable (fun a ↦ ‖φ a x‖ ^ 2) ρ ∧
      (∫ a, ‖φ a x‖ ^ 2 ∂ρ) = d)
    (hPair : ∀ x y, Integrable (fun a ↦ ‖φ a x‖ ^ 2 * ‖φ a y‖ ^ 2) ρ ∧
      (∫ a, ‖φ a x‖ ^ 2 * ‖φ a y‖ ^ 2 ∂ρ) = d ^ 2 + c (x - y)) :
    let P (i : ι) := coherentPositionMixture ρ (μ.restrict (s i)) φ
    Tendsto (fun i ↦ ∫ z, ((z.1 : ℝ) / μ.real (s i) - d) ^ 2 ∂P i) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ z, |(z.1 : ℝ) / μ.real (s i) - d| ∂P i) l (𝓝 0) := by
  let ν (i : ι) := μ.restrict (s i)
  let P (i : ι) := coherentPositionMixture ρ (ν i) φ
  let (i : ι) : IsFiniteMeasure (ν i) := ⟨by simpa [ν] using (hsf i).lt_top⟩
  let (i : ι) : IsProbabilityMeasure (P i) :=
    isProbabilityMeasure_coherentPositionMixture ρ (ν i) hφ (hφ₂ i)
  have h (i : ι) := coherentPositionMixture_terminal_moments ρ μ (hsf i) hφ (hφ₂ i)
    hc hBound hMean hPair
  exact tendsto_terminalCount_of_factorialMoments μ s hsf hVolume P (fun _ z ↦ (z.1 : ℝ))
    hc hC hBound hDecay (fun i ↦ (h i).1.1) (fun i ↦ (h i).2.1)
    (fun i ↦ (h i).1.2) (fun i ↦ (h i).2.2)

end
end BoseEinstein
