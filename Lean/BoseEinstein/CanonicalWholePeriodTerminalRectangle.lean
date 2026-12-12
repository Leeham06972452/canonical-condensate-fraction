import BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile
import BoseEinstein.CanonicalTerminalRectangleMeasuredProfile

/-! Terminal transport on the actual warm whole-period canonical remainder. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere
open scoped ENNReal Classical BigOperators

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)

local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "κ" => wholePeriodCanonicalRemainderReference b T k v
local notation "markW" => wholePeriodCanonicalMarkWeight b
local notation "norm" => wholePeriodCanonicalNormalization b v T

open private measurable_wholePeriodRemainder_mk from BoseEinstein.OpenArmWholePeriodCanonicalRemainder

theorem isFiniteMeasure_wholePeriodCanonicalRemainderReference {α : ℝ} (hα : 0 < α)
    (hZ : 0 < interactionPartitionFunction b v T) : IsFiniteMeasure (κ α) := by
  have hZ' : (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hZ)
  have hN : (b.particles.factorial : ℝ≥0∞)⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.factorial_pos b.particles)
  have hNorm : norm < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hZ' hN) hN
  have hMark (m : Fin b.particles → Bool) : markW α m < ⊤ := ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hα)) ENNReal.ofReal_lt_top
  refine ⟨?_⟩
  rw [wholePeriodCanonicalRemainderReference, Measure.smul_apply, Measure.finsetSum_apply]
  refine ENNReal.mul_lt_top hNorm (ENNReal.sum_lt_top.mpr fun i _ ↦ ?_)
  rw [Measure.smul_apply, Measure.map_apply (measurable_wholePeriodRemainder_mk b T k i) MeasurableSet.univ, preimage_univ]
  exact ENNReal.mul_lt_top (hMark (rep i).2.2.1) (measure_lt_top _ _)

variable (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "profile" => wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors
local notation "marginals" => WholePeriodCanonicalPositiveMarginals b v T k r reg clearance cap visitors

/-- Real terminal profile affinities fit the actual retained-home
whole-period comparison. -/
theorem ofReal_wholePeriodCanonicalTerminalAffinity_le_openCycleKernel {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (q : ℝ) (x y : Torus b.side) (home₁ home₂ : Set (Torus b.side))
    (hXY : marginals q x y) (hYX : marginals q y x)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (f g : Rem → ℝ) (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p)
    (hfLe : ∀ p, ENNReal.ofReal (ρ * f p) ≤ profile q home₁ x p)
    (hgLe : ∀ p, ENNReal.ofReal (ρ * g p) ≤ profile q home₂ y p) :
    ENNReal.ofReal ρ * ENNReal.ofReal (∫ p, Real.sqrt (f p * g p) ∂κ α) ≤ canonicalOpenCycleKernel b v T x y := by
  let w (p : Rem) := Real.sqrt ((ρ * f p) * (ρ * g p))
  have hw (p : Rem) : w p = ρ * Real.sqrt (f p * g p) := by
    change Real.sqrt ((ρ * f p) * (ρ * g p)) = _
    rw [show (ρ * f p) * (ρ * g p) = ρ ^ 2 * (f p * g p) by ring,
      Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ]
  have hL : ENNReal.ofReal (∫ p, w p ∂κ α) ≤ ∫⁻ p, ENNReal.ofReal (w p) ∂κ α := by
    by_cases hI : Integrable w (κ α)
    · exact (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)).le
    · rw [integral_undef hI, ENNReal.ofReal_zero]
      exact bot_le
  calc
    _ = ENNReal.ofReal (∫ p, w p ∂κ α) := by
      rw [← ENNReal.ofReal_mul hρ, show (fun p ↦ w p) = fun p ↦ ρ * Real.sqrt (f p * g p) from funext hw,
        integral_const_mul]
    _ ≤ ∫⁻ p, ENNReal.ofReal (w p) ∂κ α := hL
    _ ≤ ∫⁻ p, (profile q home₁ x p * profile q home₂ y p) ^ (1 / 2 : ℝ) ∂κ α := by
      apply lintegral_mono
      intro p
      have h₀ := mul_nonneg hρ (hf p)
      have h₁ := mul_nonneg hρ (hg p)
      change ENNReal.ofReal (Real.sqrt ((ρ * f p) * (ρ * g p))) ≤ _
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h₀ h₁) (by norm_num),
        ENNReal.ofReal_mul h₀]
      exact ENNReal.rpow_le_rpow (mul_le_mul' (hfLe p) (hgLe p)) (by norm_num)
    _ ≤ _ := wholePeriodCanonicalRetainedHomeAffinity_le_openCycleKernel b T k v r reg clearance cap visitors
      hα hα₁ q x y home₁ home₂ hXY hYX

/-- The terminal rectangle estimate on the true whole-period remainder.
The two terminal profile bounds and three deletion transport errors are
the quantitative inputs. -/
theorem canonicalTerminalRectangle_ge_of_wholePeriodRemainderTransport_of_marginals
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hZ : 0 < interactionPartitionFunction b v T) (q : ℝ)
    {U V : Set (Torus b.side)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU₀ : uniformInsertedRoot b.side U ≠ 0) (hV₀ : uniformInsertedRoot b.side V ≠ 0)
    (hMarginal : ∀ x ∈ U, ∀ y ∈ V, marginals q x y ∧ marginals q y x)
    (home₁ home₂ : Set (Torus b.side)) {f g : Rem × Torus b.side → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ p, 0 ≤ f p) (hg₀ : ∀ p, 0 ≤ g p)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hfLe : ∀ x ∈ U, ∀ p, ENNReal.ofReal (ρ * f (p, x)) ≤ profile q home₁ x p)
    (hgLe : ∀ y ∈ V, ∀ p, ENNReal.ofReal (ρ * g (p, y)) ≤ profile q home₂ y p)
    (P Q Pacc Qacc : Measure Rem) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteMeasure Pacc] [IsFiniteMeasure Qacc] (hSubF : Pacc ≤ P) (hSubG : Qacc ≤ Q)
    {a εF εG εT : ℝ} (hεF : 0 ≤ εF) (hεG : 0 ≤ εG) (hεT : 0 ≤ εT)
    (hMassF : a ≤ Pacc.real univ) (hMassG : a ≤ Qacc.real univ) :
    let μ := uniformInsertedRoot b.side
    let μU := terminalEndpointMeasure volume U
    let μV := terminalEndpointMeasure volume V
    let fMass := fun p ↦ ∫ x, f (p, x) ∂μU
    let gMass := fun p ↦ ∫ y, g (p, y) ∂μV
    (∀ p, Integrable (fun x ↦ f (p, x)) μU) →
    (∀ p, Integrable (fun y ↦ g (p, y)) μV) →
    Integrable fMass (κ α) → Integrable gMass (κ α) →
    (∀ᵐ p ∂κ α, ∀ x ∈ U, f (p, x) ≤ D * fMass p) →
    (∀ᵐ p ∂κ α, ∀ y ∈ V, g (p, y) ≤ D * gMass p) →
    SignedMeasure.totalVariation ((κ α).withDensityᵥ fMass - P.toSignedMeasure) univ ≤ ENNReal.ofReal εF →
    SignedMeasure.totalVariation ((κ α).withDensityᵥ gMass - Q.toSignedMeasure) univ ≤ ENNReal.ofReal εG →
    (Pacc.toSignedMeasure - Qacc.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εT →
    ENNReal.ofReal (ρ * ((a - εT / 2 - εF - εG) / D)) * (μ U * μ V) ≤
      ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  let _ : IsFiniteMeasure (κ α) := isFiniteMeasure_wholePeriodCanonicalRemainderReference b T k v hα hZ
  let _ : SigmaFinite (κ α) := IsFiniteMeasure.toSigmaFinite _
  have hOpen (x : Torus b.side) (hx : x ∈ U) (y : Torus b.side) (hy : y ∈ V) :
      ENNReal.ofReal ρ * ENNReal.ofReal (∫ p, Real.sqrt (f (p, x) * g (p, y)) ∂κ α) ≤ canonicalOpenCycleKernel b v T x y :=
    ofReal_wholePeriodCanonicalTerminalAffinity_le_openCycleKernel b T k v r reg clearance cap visitors hα hα₁ q x y
      home₁ home₂ (hMarginal x hx y hy).1 (hMarginal x hx y hy).2 hρ.le (fun p ↦ f (p, x)) (fun p ↦ g (p, y))
        (fun _ ↦ hf₀ _) (fun _ ↦ hg₀ _) (hfLe x hx) (hgLe y hy)
  exact canonicalTerminalRectangle_ge_of_transportMeasuresAffinity_ae b v T (κ α) hU hV hU₀ hV₀ hf hg hf₀ hg₀
    hρ hD hOpen P Q Pacc Qacc hSubF hSubG hεF hεG hεT hMassF hMassG

end
end BoseEinstein
