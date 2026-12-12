import BoseEinstein.ExchangeFillingMixedOccupationMass
import BoseEinstein.FockSpectralComparison

/-! Number observables of the actual mixed native occupation marginal. -/
namespace BoseEinstein

open MeasureTheory
open scoped Classical BigOperators ENNReal

noncomputable section

variable {S : Type} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]
variable (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]

local instance manyChartNumberObservableOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option maxHeartbeats 1450000 in
/-- A positive number test agrees exactly with the weighted original
occupation probabilities when the Fock sector weights are their actual traces. -/
theorem exchangeFilling_numberObservable_eq_occupation {I : Type} (N : I → ℕ) (s : S) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hNorm : ∀ i, ‖W i‖ = 1)
    {L : SideLength} {v : Interaction} (out : FockSpectralTrial L v)
    (hNumber : ∀ n, out.numberWeight n = ∑' z : ExchangeMixedArmFiber N s n, p z.val.1 * ‖W z.val.1 z.val.2‖ ^ 2)
    (G : ℕ → ℝ) (hG₀ : ∀ n, 0 ≤ G n) (B : ℕ → ℝ) (hBound : ∀ n m, n ≤ m → G n ≤ B m)
    (hMoment : Summable (fun i ↦ p i * B (N i))) :
    (∑' n, out.numberWeight n * G n) =
      ∑' i, p i * ∑ k : ExchangeOccupations S (Fintype.card (Fin (N i))), G (k.val s) * ‖W i k‖ ^ 2 := by
  let Occ (i : I) := ExchangeOccupations S (Fintype.card (Fin (N i)))
  let F (z : Σ i, Occ i) := p z.1 * (G (z.2.val s) * ‖W z.1 z.2‖ ^ 2)
  have hF₀ (z : Σ i, Occ i) : 0 ≤ F z := mul_nonneg (hp z.1) (mul_nonneg (hG₀ _) (sq_nonneg _))
  have hCount (i : I) (k : Occ i) : k.val s ≤ N i :=
    (Finset.single_le_sum (f := k.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans_eq
      (k.property.trans (Fintype.card_fin _))
  have hMass (i : I) : (∑ k : Occ i, ‖W i k‖ ^ 2) = 1 := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (W i)
    simpa only [hNorm i, ENNReal.toReal_ofNat, Real.rpow_two, one_pow, tsum_fintype] using h.tsum_eq
  have hRow (i : I) : (∑' k : Occ i, F ⟨i, k⟩) = p i * ∑ k : Occ i, G (k.val s) * ‖W i k‖ ^ 2 := by
    rw [tsum_fintype, Finset.mul_sum]
  have hRows : Summable (fun i ↦ ∑' k : Occ i, F ⟨i, k⟩) := hMoment.of_nonneg_of_le
    (fun i ↦ tsum_nonneg (fun k ↦ hF₀ ⟨i, k⟩)) (fun i ↦ by
      rw [hRow]
      apply mul_le_mul_of_nonneg_left _ (hp i)
      calc
        _ ≤ ∑ k : Occ i, B (N i) * ‖W i k‖ ^ 2 := Finset.sum_le_sum (fun k _ ↦
          mul_le_mul_of_nonneg_right (hBound _ _ (hCount i k)) (sq_nonneg _))
        _ = _ := by rw [← Finset.mul_sum, hMass, mul_one])
  have hF : Summable F := (summable_sigma_of_nonneg hF₀).2
    ⟨fun i ↦ (hasSum_fintype (fun k : Occ i ↦ F ⟨i, k⟩)).summable, hRows⟩
  have hReindex := hF.hasSum.tsum_fiberwise (fun z : Σ i, Occ i ↦ z.2.val s)
  have hFiber (n : ℕ) : (∑' z : ExchangeMixedArmFiber N s n, F z.val) = out.numberWeight n * G n := by
    have hEq (z : ExchangeMixedArmFiber N s n) : F z.val = (p z.val.1 * ‖W z.val.1 z.val.2‖ ^ 2) * G n := by
      unfold F
      rw [z.property]
      ring
    rw [tsum_congr hEq, tsum_mul_right, hNumber]
  calc
    _ = ∑' n, ∑' z : ExchangeMixedArmFiber N s n, F z.val := tsum_congr (fun n ↦ (hFiber n).symm)
    _ = ∑' z, F z := hReindex.tsum_eq
    _ = ∑' i, ∑' k : Occ i, F ⟨i, k⟩ := hF.tsum_sigma' (fun i ↦ (hasSum_fintype (fun k : Occ i ↦ F ⟨i, k⟩)).summable)
    _ = _ := tsum_congr hRow

end
end BoseEinstein
