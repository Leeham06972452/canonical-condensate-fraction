import BoseEinstein.ExchangeFillingNativeBosonicProduct
import BoseEinstein.LocalExchangeOutputMarginalPosition

/-! Exact physical position tests of the normalized native product input. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal InnerProductSpace

open private waveRelabel waveRelabel_ae measurePreserving_waveRelabel
  from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private orderedSymmetricSum orderedSymmetricNormalization from BoseEinstein.ExchangeFillingNativeInputNormalization
open private orderedProductL2 orderedProductL2_ae orderedProductL2_support waveRelabel_orderedProductL2
  from BoseEinstein.ExchangeFillingNativeBosonicProduct
open private exchangeFillingPhysicalConfiguration exchangeFillingAuxiliaryConfiguration
  from BoseEinstein.ExchangeFillingNativeProductInput
open private inner_boundedRealMultiplication_re from BoseEinstein.LocalExchangeOutputMarginalPosition

noncomputable section

variable (b c : Box)
local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side
local notation "PointVolume" => localExchangeSumVolume b.side c.side
local notation "NativeVolume" => Measure.pi fun _ : Labels ↦ PointVolume
local notation "Branch" => exchangeFillingOrderedInputBranch b c
local notation "Wave" => Lp ℂ 2 NativeVolume
local instance : IsFiniteMeasure PointVolume := by unfold localExchangeSumVolume; infer_instance

private theorem boundedRealMultiplication_comm_waveRelabel
    (G : (Labels → Point) → ℝ) (hG : MemLp (fun x ↦ (G x : ℂ)) ∞ NativeVolume)
    (hSym : ∀ (σ : Equiv.Perm Labels) x, G (x ∘ σ) = G x)
    (σ : Equiv.Perm Labels) (F : Wave) :
    waveRelabel σ (boundedRealMultiplication G hG F) = boundedRealMultiplication G hG (waveRelabel σ F) := by
  apply Lp.ext
  let hσ := (measurePreserving_waveRelabel (μ := PointVolume) σ).quasiMeasurePreserving
  filter_upwards [waveRelabel_ae σ (boundedRealMultiplication G hG F),
    hσ.ae (boundedRealMultiplication_ae G hG F),
    boundedRealMultiplication_ae G hG (waveRelabel σ F), waveRelabel_ae σ F] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, hSym]

set_option maxHeartbeats 1600000 in
/-- Normalized native bosonic symmetrization preserves the position expectation
of every label-invariant bounded real test of the ordered physical product. -/
theorem exchangeFillingNativeBosonicTensor_weightedPosition_eq_ordered
    (f : BosonicL2 b) (g : BosonicL2 c)
    (G : (Labels → Point) → ℝ) (hG : MemLp (fun x ↦ (G x : ℂ)) ∞ NativeVolume)
    (hSym : ∀ (σ : Equiv.Perm Labels) x, G (x ∘ σ) = G x) :
    (∫ x, G x * ‖(exchangeFillingNativeBosonicTensor b c f g).val x‖ ^ 2 ∂NativeVolume) =
      ∫ x, G x * ‖orderedProductL2 b c f g x‖ ^ 2 ∂NativeVolume := by
  let F := orderedProductL2 b c f g
  let P := boundedRealMultiplication G hG
  let S := exchangeFillingNativeNormalizedSymmetrize b c
  have hComm (σ : Equiv.Perm Labels) : waveRelabel σ (P F) = P (waveRelabel σ F) :=
    boundedRealMultiplication_comm_waveRelabel b c G hG hSym σ F
  have hOff : ∀ᵐ x ∂NativeVolume, x ∉ Branch → P F x = 0 := by
    filter_upwards [boundedRealMultiplication_ae G hG F, orderedProductL2_support b c f g] with x hx hF hxB
    rw [hx, hF hxB, mul_zero]
  have hStab (σ : Equiv.Perm Labels) (hσ : exchangeFillingOrderedInputTag b c ∘ σ =
      exchangeFillingOrderedInputTag b c) : waveRelabel σ (P F) = P F := by
    rw [hComm, waveRelabel_orderedProductL2 b c f g σ hσ]
  have hPS : (S (P F)).val = P (S F).val := by
    change (((Real.sqrt (orderedSymmetricNormalization b c))⁻¹ : ℝ) : ℂ) • orderedSymmetricSum b c (P F) =
      P ((((Real.sqrt (orderedSymmetricNormalization b c))⁻¹ : ℝ) : ℂ) • orderedSymmetricSum b c F)
    simp only [orderedSymmetricSum, map_smul, map_sum, hComm]
  have hInner := inner_exchangeFillingNativeNormalizedSymmetrize b c
    (orderedProductL2_support b c f g) hOff hStab
  change ⟪(S F).val, (S (P F)).val⟫_ℂ = ⟪F, P F⟫_ℂ at hInner
  rw [hPS] at hInner
  exact (inner_boundedRealMultiplication_re G hG (S F).val).symm.trans
    ((congrArg Complex.re hInner).trans (inner_boundedRealMultiplication_re G hG F))

set_option maxHeartbeats 1750000 in
/-- A native label-invariant test whose ordered readout sees only the physical
coordinates is exactly the original physical position expectation. -/
theorem exchangeFillingNativeBosonicTensor_weightedPosition_eq_physical
    (f : BosonicL2 b) (g : BosonicL2 c) (hg : ‖g‖ = 1)
    (G : (Labels → Point) → ℝ) (hMeas : Measurable G)
    (hG : MemLp (fun x ↦ (G x : ℂ)) ∞ NativeVolume)
    (hSym : ∀ (σ : Equiv.Perm Labels) x, G (x ∘ σ) = G x)
    (Q : Configuration b → ℝ)
    (hTest : ∀ (z : Configuration b × Configuration c), G (exchangeFillingEmbedOrderedInput b c z) = Q z.1) :
    (∫ x, G x * ‖(exchangeFillingNativeBosonicTensor b c f g).val x‖ ^ 2 ∂NativeVolume) =
      ∫ X, Q X * ‖f.val X‖ ^ 2 := by
  rw [exchangeFillingNativeBosonicTensor_weightedPosition_eq_ordered b c f g G hG hSym]
  let F := orderedProductL2 b c f g
  let V (x : Labels → Point) := G x * ‖F x‖ ^ 2
  have hOff := orderedProductL2_support b c f g
  have hRestrict : (∫ x, V x ∂NativeVolume) = ∫ x in Branch, V x ∂NativeVolume := by
    rw [← integral_indicator (measurableSet_exchangeFillingOrderedInputBranch b c)]
    apply integral_congr_ae
    filter_upwards [hOff] with x hx
    by_cases hB : x ∈ Branch
    · rw [indicator_of_mem hB]
    · rw [indicator_of_notMem hB]
      unfold V
      rw [hx hB, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  let E := exchangeFillingEmbedOrderedInput b c
  let hE := measurePreserving_exchangeFillingEmbedOrderedInput b c
  have hAE := hE.quasiMeasurePreserving.ae (ae_restrict_le (s := Branch) (orderedProductL2_ae b c f g))
  change (∫ x, V x ∂NativeVolume) = _
  have hMeasV : Measurable V := hMeas.mul ((Lp.stronglyMeasurable F).measurable.norm.pow_const (2 : ℕ))
  let prodVol := Measure.prod (volume : Measure (Configuration b)) (volume : Measure (Configuration c))
  have hI := integral_map (μ := prodVol) hE.measurable.aemeasurable hMeasV.aestronglyMeasurable
  rw [hE.map_eq] at hI
  rw [hRestrict, hI]
  let tot (z : Configuration b × Configuration c) := (Q z.1 * ‖f.val z.1‖ ^ 2) * ‖g.val z.2‖ ^ 2
  have hProd : (∫ z, V (E z) ∂prodVol) = ∫ z, tot z ∂prodVol := by
    apply integral_congr_ae
    filter_upwards [hAE] with z hz
    have hWave : F (E z) = exchangeFillingNativeProductValue b c f.val g.val (E z) := hz
    have hB : E z ∈ Branch := by constructor <;> intro i <;> rfl
    have hEval : F (E z) = f.val z.1 * g.val z.2 := by
      rw [hWave, exchangeFillingNativeProductValue, ite_eq_left hB]
      rfl
    change G (E z) * ‖F (E z)‖ ^ 2 = _
    have hGz : G (E z) = Q z.1 := hTest z
    rw [hGz, hEval, norm_mul, mul_pow, ← mul_assoc]
  refine hProd.trans ?_
  change (∫ z : Configuration b × Configuration c,
    (Q z.1 * ‖f.val z.1‖ ^ 2) * ‖g.val z.2‖ ^ 2
    ∂((volume : Measure (Configuration b)).prod (volume : Measure (Configuration c)))) = _
  rw [integral_prod_mul (fun X ↦ Q X * ‖f.val X‖ ^ 2) (fun Y ↦ ‖g.val Y‖ ^ 2)]
  have hNorm := norm_toLp_complex_sq (Lp.memLp g.val)
  rw [Lp.toLp_coeFn] at hNorm
  have hg' : ‖g.val‖ = 1 := hg
  rw [← hNorm, hg', one_pow, mul_one]

end
end BoseEinstein
