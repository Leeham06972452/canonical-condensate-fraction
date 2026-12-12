import BoseEinstein.ExchangeFillingManyChartGradedProbe
import BoseEinstein.ExchangeFillingManyChartJointSpectrum

/-! Exact normalized particle-number weights of any native arm. -/
namespace BoseEinstein

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace
noncomputable section

open private hasSum_exchangeFillingLpNorm from BoseEinstein.ExchangeFillingManyChartOccupationAmbient

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]
variable (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]
local notation "Rest[" s "]" => ({t : S // t ≠ s} → ℕ)

private def exchangeFillingNumberLawEquiv {J : Type*} (s : S) : (ℕ × J × Rest[s]) ≃ J × (S → ℕ) :=
  ((Equiv.prodAssoc ℕ J Rest[s]).symm.trans
    (((Equiv.prodComm ℕ J).prodCongr (Equiv.refl Rest[s])).trans (Equiv.prodAssoc J ℕ Rest[s]))).trans
      ((Equiv.refl J).prodCongr (Equiv.piSplitAt s (fun _ : S ↦ ℕ)).symm)

set_option maxHeartbeats 1000000 in
omit [∀ s, IsFiniteMeasure (μ s)] in
/-- The exact marginal number mass uses all and only genuine occupation
sectors and is normalized as soon as the incident spectral weights are. -/
theorem hasSum_exchangeFillingNativeArmNumberWeight {J : Type*} (s : S)
    (ψ : J → ExchangeFillingOccupationAmbient μ) (p : J → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hP : HasSum p 1) (hψ : ∀ a, ‖ψ a‖ = 1) :
    HasSum (fun n ↦ ∑' ad : J × Rest[s], p ad.1 * ‖ψ ad.1 (exchangeFillingGradedArmCounts s n ad.2)‖ ^ 2) 1 := by
  let f (ak : J × (S → ℕ)) := p ak.1 * ‖ψ ak.1 ak.2‖ ^ 2
  have hf₀ (ak : J × (S → ℕ)) : 0 ≤ f ak := mul_nonneg (hp ak.1) (sq_nonneg _)
  have hRow (a : J) : HasSum (fun k : S → ℕ ↦ f (a, k)) (p a) := by
    have hNorm : HasSum (fun k : S → ℕ ↦ ‖ψ a k‖ ^ 2) (‖ψ a‖ ^ 2) :=
      hasSum_exchangeFillingLpNorm (H := fun k ↦ ExchangeSectorL2 μ k) (ψ a)
    simpa only [hψ a, one_pow, mul_one] using hNorm.mul_left (p a)
  have hf : Summable f := (summable_prod_of_nonneg hf₀).2 ⟨fun a ↦ (hRow a).summable,
    hP.summable.congr fun a ↦ (hRow a).tsum_eq.symm⟩
  have hF : HasSum f 1 := ((hf.hasSum.prod_fiberwise hRow).unique hP) ▸ hf.hasSum
  let e := exchangeFillingNumberLawEquiv (J := J) s
  let g (nad : ℕ × J × Rest[s]) := p nad.2.1 * ‖ψ nad.2.1 (exchangeFillingGradedArmCounts s nad.1 nad.2.2)‖ ^ 2
  have hG : HasSum g 1 := (e.hasSum_iff (f := f)).mpr hF
  exact hG.prod_fiberwise (fun n ↦ (hG.summable.prod_factor n).hasSum)

omit [∀ s, IsFiniteMeasure (μ s)] in
set_option maxHeartbeats 1000000 in
/-- Each actual arm inherits the finite number moment of the incident total. -/
theorem summable_exchangeFillingNativeArmNumberMoment {J : Type*} (s : S)
    (ψ : J → ExchangeFillingOccupationAmbient μ) (p : J → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hψ : ∀ a, ‖ψ a‖ = 1) (N : J → ℕ)
    (hSupport : ∀ a k, (∑ j, k j) ≠ N a → ψ a k = 0)
    (hN : Summable (fun a ↦ p a * (N a : ℝ))) :
    Summable (fun n ↦ (∑' ad : J × Rest[s], p ad.1 * ‖ψ ad.1 (exchangeFillingGradedArmCounts s n ad.2)‖ ^ 2) * (n : ℝ)) := by
  let f (ak : J × (S → ℕ)) := (p ak.1 * ‖ψ ak.1 ak.2‖ ^ 2) * (ak.2 s : ℝ)
  let g (ak : J × (S → ℕ)) := (p ak.1 * (N ak.1 : ℝ)) * ‖ψ ak.1 ak.2‖ ^ 2
  have hg₀ (ak : J × (S → ℕ)) : 0 ≤ g ak := mul_nonneg (mul_nonneg (hp ak.1) (Nat.cast_nonneg _)) (sq_nonneg _)
  have hRow (a : J) : HasSum (fun k : S → ℕ ↦ g (a, k)) (p a * (N a : ℝ)) := by
    have hNorm : HasSum (fun k : S → ℕ ↦ ‖ψ a k‖ ^ 2) (‖ψ a‖ ^ 2) :=
      hasSum_exchangeFillingLpNorm (H := fun k ↦ ExchangeSectorL2 μ k) (ψ a)
    simpa only [hψ a, one_pow, mul_one] using hNorm.mul_left (p a * (N a : ℝ))
  have hg : Summable g := (summable_prod_of_nonneg hg₀).2 ⟨fun a ↦ (hRow a).summable,
    hN.congr fun a ↦ (hRow a).tsum_eq.symm⟩
  have hf₀ (ak : J × (S → ℕ)) : 0 ≤ f ak := mul_nonneg (mul_nonneg (hp ak.1) (sq_nonneg _)) (Nat.cast_nonneg _)
  have hfg (ak : J × (S → ℕ)) : f ak ≤ g ak := by
    by_cases h : (∑ j, ak.2 j) = N ak.1
    · have hk : ak.2 s ≤ N ak.1 := h ▸ Finset.single_le_sum (f := ak.2) (fun i _ ↦ Nat.zero_le (ak.2 i)) (Finset.mem_univ s)
      dsimp only [f, g]
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (hp ak.1)) (sq_nonneg _)
    · have hk := hSupport ak.1 ak.2 h
      simp [f, g, hk]
  have hf := hg.of_nonneg_of_le hf₀ hfg
  let e := exchangeFillingNumberLawEquiv (J := J) s
  let w (nad : ℕ × J × Rest[s]) := (p nad.2.1 * ‖ψ nad.2.1 (exchangeFillingGradedArmCounts s nad.1 nad.2.2)‖ ^ 2) * (nad.1 : ℝ)
  have hw : Summable w := (hf.comp_injective e.injective).congr fun nad ↦ by
    change (p nad.2.1 * ‖ψ nad.2.1 (exchangeFillingGradedArmCounts s nad.1 nad.2.2)‖ ^ 2) *
      (exchangeFillingGradedArmCounts s nad.1 nad.2.2 s : ℝ) = w nad
    rw [exchangeFillingGradedArmCounts_self]
  have hOuter := ((summable_prod_of_nonneg (f := w) (fun nad ↦ mul_nonneg
    (mul_nonneg (hp nad.2.1) (sq_nonneg _)) (Nat.cast_nonneg _))).mp hw).2
  simpa only [w, tsum_mul_right] using hOuter

/-- The isometric embedding of any actual sector spectral wave remains
supported on its incident total particle number. -/
theorem exchangeFillingOccupationSpectralWave_eq_zero_of_total_ne {J : ℕ → Type*}
    (W : ∀ n, J n → ExchangeOccupationHilbertSum (I := Fin n) μ) (a : Σ n, J n) (k : S → ℕ)
    (h : (∑ s, k s) ≠ a.1) : exchangeFillingOccupationSpectralWave μ W a k = 0 := by
  rw [exchangeFillingOccupationSpectralWave, exchangeFillingOccupationFockToAmbient_apply,
    lp.single_apply_ne _ _ _ h]
  rfl

end
end BoseEinstein
