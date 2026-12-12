import BoseEinstein.WarmTransportProfileBound
import BoseEinstein.DeletionTransportCommonAcceptedLaw

/-! Endpoint averaging and the finite deletion measure of the warm profile. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere
open scoped ENNReal

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "κ" => wholePeriodCanonicalRemainderReference b T k v
local notation "profile" => wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors

/-- The warm physical profile divided by the density scale used in the
terminal rectangle estimate. -/
def warmTransportTerminalDensity (q : ℝ) (home : Set X) (ρ : ℝ) (p : Rem × X) : ℝ :=
  (profile q home p.2 p.1).toReal / ρ

local notation "density" => warmTransportTerminalDensity b T k v r reg clearance cap visitors

/-- The endpoint average of the actual retained warm diagonal. -/
def warmTransportTerminalMean (q : ℝ) (home U : Set X) (ρ : ℝ) (p : Rem) : ℝ :=
  ∫ x, density q home ρ (p, x) ∂terminalEndpointMeasure volume U

local notation "mean" => warmTransportTerminalMean b T k v r reg clearance cap visitors

theorem warmTransportTerminalDensity_nonneg (q : ℝ) (home : Set X) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : Rem × X) :
    0 ≤ density q home ρ p := div_nonneg ENNReal.toReal_nonneg hρ

theorem ofReal_mul_warmTransportTerminalDensity {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (home : Set X) {ρ : ℝ} (hρ : 0 < ρ) (p : Rem × X) :
    ENNReal.ofReal (ρ * density q home ρ p) = profile q home p.2 p.1 := by
  rw [warmTransportTerminalDensity, mul_comm ρ, div_mul_cancel₀ _ hρ.ne', ENNReal.ofReal_toReal]
  exact wholePeriodCanonicalTerminalProfile_ne_top b T k v r reg clearance cap visitors hq hq₁ home p.2 p.1

theorem warmTransportTerminalDensity_integrable {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {α : ℝ} (hα : 0 < α) (hZ : 0 < interactionPartitionFunction b v T)
    (home : Set X) {ρ : ℝ} (hρ : 0 < ρ)
    (hMeas : Measurable (fun p : Rem × X ↦ profile q home p.2 p.1)) (μ : Measure X) [IsFiniteMeasure μ] :
    (∀ p, Integrable (fun x ↦ density q home ρ (p, x)) μ) ∧
      Integrable (fun p ↦ ∫ x, density q home ρ (p, x) ∂μ) (κ α) := by
  let _ : IsFiniteMeasure (κ α) := isFiniteMeasure_wholePeriodCanonicalRemainderReference b T k v hα hZ
  obtain ⟨C, hC, hBound⟩ := exists_wholePeriodCanonicalTerminalProfile_bound b T k v r reg clearance cap visitors hq hq₁
  have hF : Measurable (density q home ρ) := hMeas.ennreal_toReal.div_const ρ
  have hNonneg := warmTransportTerminalDensity_nonneg b T k v r reg clearance cap visitors q home hρ.le
  let D : ℝ := C.toReal / ρ
  have hLe (p : Rem × X) : density q home ρ p ≤ D :=
    div_le_div_of_nonneg_right (ENNReal.toReal_mono hC (hBound home p.2 p.1)) hρ.le
  have hI (p : Rem) : Integrable (fun x ↦ density q home ρ (p, x)) μ := by
    apply (integrable_const D).mono' (hF.comp measurable_prodMk_left).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hNonneg (p, x))).symm ▸ hLe (p, x)
  refine ⟨hI, ?_⟩
  apply (integrable_const (μ.real univ * D)).mono' hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ hNonneg (p, x))]
  exact (integral_mono (hI p) (integrable_const _) (fun x ↦ hLe (p, x))).trans_eq (by simp [smul_eq_mul])

/-- The ENNReal deletion law is the endpoint average of the retained
diagonal on the canonical remainder, at the same density scale. -/
def warmTransportTerminalDeletionLaw (α q : ℝ) (home U : Set X) (ρ : ℝ) : Measure Rem :=
  (κ α).withDensity (fun p ↦ (ENNReal.ofReal ρ)⁻¹ *
    ∫⁻ x, profile q home x p ∂terminalEndpointMeasure volume U)

local notation "law" => warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors

theorem warmTransportTerminalDeletionLaw_eq_withDensity_mean {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (α : ℝ) (home U : Set X) {ρ : ℝ} (hρ : 0 < ρ)
    (hMeas : Measurable (fun p : Rem × X ↦ profile q home p.2 p.1))
    (hI : ∀ p, Integrable (fun x ↦ density q home ρ (p, x)) (terminalEndpointMeasure volume U)) :
    law α q home U ρ = (κ α).withDensity (fun p ↦ ENNReal.ofReal (mean q home U ρ p)) := by
  unfold warmTransportTerminalDeletionLaw
  congr 1
  funext p
  have hF : Measurable (fun x ↦ density q home ρ (p, x)) :=
    (hMeas.ennreal_toReal.div_const ρ).comp measurable_prodMk_left
  let c := ENNReal.ofReal ρ
  have hc₀ : c ≠ 0 := (ENNReal.ofReal_pos.mpr hρ).ne'
  have hcTop : c ≠ ∞ := ENNReal.ofReal_ne_top
  rw [warmTransportTerminalMean, ofReal_integral_eq_lintegral_ofReal (hI p)
    (Filter.Eventually.of_forall fun x ↦ warmTransportTerminalDensity_nonneg b T k v r reg clearance cap visitors
      q home hρ.le (p, x))]
  have hEq (x : X) : profile q home x p = c * ENNReal.ofReal (density q home ρ (p, x)) := by
    rw [← ENNReal.ofReal_mul hρ.le,
      ofReal_mul_warmTransportTerminalDensity b T k v r reg clearance cap visitors hq hq₁ home hρ (p, x)]
  simp_rw [hEq]
  rw [lintegral_const_mul _ hF.ennreal_ofReal, ← mul_assoc, ENNReal.inv_mul_cancel hc₀ hcTop, one_mul]

theorem isFiniteMeasure_warmTransportTerminalDeletionLaw {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (α : ℝ) (home U : Set X) {ρ : ℝ} (hρ : 0 < ρ)
    (hMeas : Measurable (fun p : Rem × X ↦ profile q home p.2 p.1))
    (hI : ∀ p, Integrable (fun x ↦ density q home ρ (p, x)) (terminalEndpointMeasure volume U))
    (hMean : Integrable (mean q home U ρ) (κ α)) : IsFiniteMeasure (law α q home U ρ) := by
  rw [warmTransportTerminalDeletionLaw_eq_withDensity_mean b T k v r reg clearance cap visitors hq hq₁
    α home U hρ hMeas hI]
  exact isFiniteMeasure_withDensity_ofReal hMean.2

theorem warmTransportTerminalDeletionLaw_toSignedMeasure {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (α : ℝ) (home U : Set X) {ρ : ℝ} (hρ : 0 < ρ)
    (hMeas : Measurable (fun p : Rem × X ↦ profile q home p.2 p.1))
    (hI : ∀ p, Integrable (fun x ↦ density q home ρ (p, x)) (terminalEndpointMeasure volume U))
    (hMean : Integrable (mean q home U ρ) (κ α)) :
    let _ : IsFiniteMeasure (law α q home U ρ) :=
      isFiniteMeasure_warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors hq hq₁
      α home U hρ hMeas hI hMean
    (law α q home U ρ).toSignedMeasure = (κ α).withDensityᵥ (mean q home U ρ) := by
  intro hFinite
  have hMean₀ : 0 ≤ᵐ[κ α] mean q home U ρ := Filter.Eventually.of_forall fun p ↦
    integral_nonneg fun x ↦ warmTransportTerminalDensity_nonneg b T k v r reg clearance cap visitors
      q home hρ.le (p, x)
  have hEq := warmTransportTerminalDeletionLaw_eq_withDensity_mean b T k v r reg clearance cap visitors hq hq₁
    α home U hρ hMeas hI
  ext s hs
  rw [Measure.toSignedMeasure_apply_measurable hs, hEq, measureReal_def, withDensity_apply _ hs,
    withDensityᵥ_apply hMean hs, ← ofReal_integral_eq_lintegral_ofReal hMean.restrict (ae_restrict_of_ae hMean₀),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hMean₀))]

end
end BoseEinstein
