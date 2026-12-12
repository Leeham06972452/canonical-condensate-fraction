import BoseEinstein.Thermodynamic

/-!
# Mean-square error in the joint occupation law

The probability measure is the result of measuring the plane-wave occupation
numbers in one particle sector. These lemmas apply to that measure without
requiring the occupation numbers to be independent.
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

abbrev Temperature := {T : ℝ // 0 < T}

/-- A family of joint occupation distributions for finite systems. -/
abbrev OccupationLaw := (b : Box) → Temperature → ProbabilityMeasure (Occupation b.particles)

/-- The Dirichlet series for \(\zeta(3/2)\). -/
def zetaThreeHalves : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))

theorem zetaThreeHalves_pos : 0 < zetaThreeHalves := by
  have hs : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow.2 (by norm_num : -(3 / 2 : ℝ) < -1))
  have hp (n : ℕ) : 0 < ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact hs.tsum_pos (fun n ↦ (hp n).le) 0 (hp 0)

/-- Ideal-gas transition temperature in the units \(\hbar=2m=k_B=1\). -/
def idealTemperature (ρ : ℝ) : ℝ :=
  4 * Real.pi * (ρ / zetaThreeHalves) ^ (2 / 3 : ℝ)

theorem idealTemperature_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ idealTemperature ρ := by
  unfold idealTemperature
  exact mul_nonneg (by positivity)
    (Real.rpow_nonneg (div_nonneg hρ zetaThreeHalves_pos.le) _)

theorem idealTemperature_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < idealTemperature ρ := by
  unfold idealTemperature
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos hρ zetaThreeHalves_pos) _)

/-- The ideal fraction \([1-(T/T_{\mathrm{id}})^{3/2}]_+\). -/
def idealFraction (ρ : ℝ) (T : Temperature) : ℝ :=
  max (1 - (T.val / idealTemperature ρ) ^ (3 / 2 : ℝ)) 0

theorem idealFraction_nonneg (ρ : ℝ) (T : Temperature) : 0 ≤ idealFraction ρ T :=
  le_max_right _ _

theorem idealFraction_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) (T : Temperature) :
    idealFraction ρ T ≤ 1 := by
  have hrpow := Real.rpow_nonneg
    (div_nonneg T.property.le (idealTemperature_nonneg hρ)) (3 / 2 : ℝ)
  exact max_le (by linarith) zero_le_one

/-- Expectation of the normalized count below a cutoff. -/
def meanFraction (law : OccupationLaw) (b : Box) (T : Temperature) (s : ℝ) : ℝ :=
  ∫ n, n.fraction b.side s ∂(law b T : Measure (Occupation b.particles))

/-- Expectation of the positive deviation above the ideal fraction. -/
def meanUpperTail (law : OccupationLaw) (ρ : ℝ) (b : Box) (T : Temperature) (κ : ℝ) : ℝ :=
  ∫ n, max (n.fraction b.side κ - idealFraction ρ T) 0
    ∂(law b T : Measure (Occupation b.particles))

/-- Finite-volume expectation in equation (1). -/
def meanSquareError (law : OccupationLaw) (ρ : ℝ) (b : Box) (T : Temperature) (κ : ℝ) : ℝ :=
  ∫ n, n.cutoffError b.side κ (idealFraction ρ T)
    ∂(law b T : Measure (Occupation b.particles))

theorem meanSquareError_eq_integral_sSup (law : OccupationLaw) (ρ : ℝ) (b : Box)
    (T : Temperature) {κ : ℝ} (hκ : 0 ≤ κ) :
    meanSquareError law ρ b T κ =
      ∫ n, sSup ((fun s ↦ |n.fraction b.side s - idealFraction ρ T| ^ 2) ''
        Set.Icc (0 : ℝ) κ) ∂(law b T : Measure (Occupation b.particles)) := by
  unfold meanSquareError
  congr 1
  funext n
  exact n.cutoffError_eq_sSup b.side κ (idealFraction ρ T) hκ

private theorem integrable_of_nonneg_le_one {N : ℕ} (μ : ProbabilityMeasure (Occupation N))
    {f : Occupation N → ℝ} (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) :
    Integrable f (μ : Measure (Occupation N)) := by
  have hmeas : Measurable f := Measurable.of_discrete
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun n ↦ ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 n)] using h1 n


theorem meanFraction_nonneg (law : OccupationLaw) (b : Box) (T : Temperature) (s : ℝ) :
    0 ≤ meanFraction law b T s :=
  integral_nonneg (fun n ↦ n.fraction_nonneg b.side s)

theorem meanFraction_le_one (law : OccupationLaw) (b : Box) (T : Temperature) (s : ℝ) :
    meanFraction law b T s ≤ 1 := by
  have h0 (n : Occupation b.particles) : 0 ≤ n.fraction b.side s := n.fraction_nonneg b.side s
  have h1 (n : Occupation b.particles) : n.fraction b.side s ≤ 1 := n.fraction_le_one b.side s
  simpa only [meanFraction, integral_const, probReal_univ, one_smul] using
    integral_mono (integrable_of_nonneg_le_one (law b T) h0 h1) (integrable_const 1) h1

theorem meanSquareError_nonneg (law : OccupationLaw) (ρ : ℝ) (b : Box)
    (T : Temperature) (κ : ℝ) : 0 ≤ meanSquareError law ρ b T κ :=
  integral_nonneg (fun n ↦ n.cutoffError_nonneg b.side κ (idealFraction ρ T))

theorem meanSquareError_le_one (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ) (b : Box)
    (T : Temperature) (κ : ℝ) : meanSquareError law ρ b T κ ≤ 1 := by
  have h0 (n : Occupation b.particles) : 0 ≤ n.cutoffError b.side κ (idealFraction ρ T) :=
    n.cutoffError_nonneg b.side κ (idealFraction ρ T)
  have h1 (n : Occupation b.particles) : n.cutoffError b.side κ (idealFraction ρ T) ≤ 1 :=
    n.cutoffError_le_one b.side κ (idealFraction_nonneg ρ T) (idealFraction_le_one hρ T)
  simpa only [meanSquareError, integral_const, probReal_univ, one_smul] using
    integral_mono (integrable_of_nonneg_le_one (law b T) h0 h1) (integrable_const 1) h1

theorem meanSquareError_mono (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ) (b : Box)
    (T : Temperature) {κ κ' : ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ κ') :
    meanSquareError law ρ b T κ ≤ meanSquareError law ρ b T κ' := by
  have hInt (s : ℝ) : Integrable (fun n ↦ n.cutoffError b.side s (idealFraction ρ T))
      (law b T : Measure (Occupation b.particles)) :=
    integrable_of_nonneg_le_one (law b T)
      (fun n ↦ n.cutoffError_nonneg b.side s (idealFraction ρ T))
      (fun n ↦ n.cutoffError_le_one b.side s (idealFraction_nonneg ρ T) (idealFraction_le_one hρ T))
  exact integral_mono (hInt κ) (hInt κ')
    (fun n ↦ n.cutoffError_mono b.side (idealFraction ρ T) hκ hκ')

/-- The last step of Section 12 at finite volume. A lower bound on the expected
zero-mode fraction and an upper bound on the positive tail at \(\kappa\) suffice. -/
theorem meanSquareError_le_of_tails (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ) (b : Box)
    (T : Temperature) {κ : ℝ} (hκ : 0 ≤ κ) :
    meanSquareError law ρ b T κ ≤
      idealFraction ρ T - meanFraction law b T 0 + 2 * meanUpperTail law ρ b T κ := by
  let μ : Measure (Occupation b.particles) := law b T
  let target := idealFraction ρ T
  let tail (n : Occupation b.particles) := max (n.fraction b.side κ - target) 0
  have ht0 : 0 ≤ target := idealFraction_nonneg ρ T
  have ht1 : target ≤ 1 := idealFraction_le_one hρ T
  have hFrac : Integrable (fun n ↦ n.fraction b.side 0) μ :=
    integrable_of_nonneg_le_one (law b T) (fun n ↦ n.fraction_nonneg b.side 0)
      (fun n ↦ n.fraction_le_one b.side 0)
  have hTail : Integrable tail μ :=
    integrable_of_nonneg_le_one (law b T) (fun _ ↦ le_max_right _ _)
      (fun n ↦ max_le (by linarith [n.fraction_le_one b.side κ]) zero_le_one)
  have hErr : Integrable (fun n ↦ n.cutoffError b.side κ target) μ :=
    integrable_of_nonneg_le_one (law b T)
      (fun n ↦ n.cutoffError_nonneg b.side κ target)
      (fun n ↦ n.cutoffError_le_one b.side κ ht0 ht1)
  have hUpper (n : Occupation b.particles) :
      n.cutoffError b.side κ target ≤ target - n.fraction b.side 0 + 2 * tail n := by
    have hbracket := n.cutoffError_le_tails b.side hκ ht0 ht1
    have hmono := n.fraction_mono b.side hκ
    have htail0 : 0 ≤ tail n := le_max_right _ _
    have htail : n.fraction b.side κ - target ≤ tail n := le_max_left _ _
    have hLower : max (target - n.fraction b.side 0) 0 ≤
        target - n.fraction b.side 0 + tail n := max_le (by linarith) (by linarith)
    change n.cutoffError b.side κ target ≤ _
    change n.cutoffError b.side κ target ≤ max (target - n.fraction b.side 0) 0 + tail n
      at hbracket
    linarith
  have hIntegrable : Integrable (fun n ↦ target - n.fraction b.side 0) μ :=
    (integrable_const target).sub hFrac
  calc
    meanSquareError law ρ b T κ ≤ ∫ n, target - n.fraction b.side 0 + 2 * tail n ∂μ :=
      integral_mono hErr (hIntegrable.add (hTail.const_mul 2)) hUpper
    _ = _ := by
      rw [integral_add hIntegrable (hTail.const_mul 2), integral_sub (integrable_const _) hFrac,
        integral_const_mul]
      simp [μ, target, tail, meanFraction, meanUpperTail]

end
end BoseEinstein
