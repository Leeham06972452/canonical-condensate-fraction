import BoseEinstein.ExchangeFillingManyChartNumberConservation

/-! Exact outgoing selected-arm mean in the native occupation law. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private hasSum_exchangeFillingLpNorm from BoseEinstein.ExchangeFillingManyChartOccupationAmbient
open private exchangeFillingNumberLawEquiv from BoseEinstein.ExchangeFillingManyChartNativeNumberLaw
open private hasSum_prod_of_nonneg_rows from BoseEinstein.FockHusimiSpectralCost

variable {S : Type} [Fintype S] (L : S → SideLength)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (L t)))
local notation "Rest[" t "]" => ({s : S // s ≠ t} → ℕ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The measured mean of an individual output equals its native occupation
expectation, with its first moment inherited from the incident total. -/
theorem hasSum_exchangeFillingGradedArmMean {J : Type} {v : Interaction} (t : S) (out : FockSpectralTrial (L t) v)
    (ψ : J → ExchangeFillingOccupationAmbient η) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hNorm : ∀ j, ‖ψ j‖ = 1) (N : J → ℕ)
    (hTotal : ∀ j k, (∑ s, k s) ≠ N j → ψ j k = 0) (hN : Summable (fun j ↦ p j * (N j : ℝ)))
    (hNumber : ∀ n, out.numberWeight n =
      ∑' jd : J × Rest[t], p jd.1 * ‖ψ jd.1 (exchangeFillingGradedArmCounts t n jd.2)‖ ^ 2) :
    HasSum (fun z : J × (S → ℕ) ↦ p z.1 * ‖ψ z.1 z.2‖ ^ 2 * (z.2 t : ℝ)) out.meanParticles := by
  let f (z : J × (S → ℕ)) := (p z.1 * (N z.1 : ℝ)) * ‖ψ z.1 z.2‖ ^ 2
  have hF : HasSum f (∑' j, p j * (N j : ℝ)) := by
    apply hasSum_prod_of_nonneg_rows (fun z ↦ mul_nonneg (mul_nonneg (hp z.1) (Nat.cast_nonneg _)) (sq_nonneg _))
    · intro j
      have h : HasSum (fun k : S → ℕ ↦ ‖ψ j k‖ ^ 2) (‖ψ j‖ ^ 2) :=
        hasSum_exchangeFillingLpNorm (H := fun k ↦ ExchangeSectorL2 η k) (ψ j)
      simpa only [hNorm j, one_pow, mul_one] using h.mul_left (p j * (N j : ℝ))
    · exact hN.hasSum
  let g (z : J × (S → ℕ)) := (p z.1 * ‖ψ z.1 z.2‖ ^ 2) * (z.2 t : ℝ)
  have hg : Summable g := hF.summable.of_nonneg_of_le
    (fun z ↦ mul_nonneg (mul_nonneg (hp z.1) (sq_nonneg _)) (Nat.cast_nonneg _)) fun z ↦ by
    by_cases h : (∑ t, z.2 t) = N z.1
    · have hk : z.2 t ≤ N z.1 := h ▸ Finset.single_le_sum (f := z.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
      dsimp only [f, g]
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (hp z.1)) (sq_nonneg _)
    · simp only [f, g, hTotal z.1 z.2 h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, le_refl]
  let e := exchangeFillingNumberLawEquiv (J := J) t
  let q (nd : ℕ × J × Rest[t]) := p nd.2.1 * ‖ψ nd.2.1 (exchangeFillingGradedArmCounts t nd.1 nd.2.2)‖ ^ 2 * (nd.1 : ℝ)
  have hQ : HasSum q (∑' z, g z) := (e.hasSum_iff.mpr hg.hasSum).congr_fun fun z ↦ by
    change q z = p z.2.1 * ‖ψ z.2.1 (exchangeFillingGradedArmCounts t z.1 z.2.2)‖ ^ 2 *
      (exchangeFillingGradedArmCounts t z.1 z.2.2 t : ℝ)
    rw [exchangeFillingGradedArmCounts_self]
  have hQrow := hQ.prod_fiberwise (fun n ↦ (hQ.summable.prod_factor n).hasSum)
  have hQnum : HasSum (fun n ↦ out.numberWeight n * (n : ℝ)) (∑' z, g z) := hQrow.congr_fun fun n ↦ by
    rw [hNumber n, ← tsum_mul_right]
  have hEq : (∑' z, g z) = out.meanParticles := hQnum.unique out.number_summable.hasSum
  exact hEq ▸ hg.hasSum

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
