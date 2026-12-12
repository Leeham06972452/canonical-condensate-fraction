import BoseEinstein.ExchangeCoarseUpperRoughOneColor

/-! One-color rough budget with the actual saved bounded pair energy. -/
namespace BoseEinstein

open MeasureTheory Set
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 1900000 in
/-- The native bounded exchange pays for both the massive-reference defect
and the retained local pair comparison energy, in the same units. -/
theorem exists_exchangeCoarseUpper_boundedRoughOneColor {βstar B S : ℝ}
    (hβstar : 0 < βstar) (hB : 0 ≤ B) (hS : 0 ≤ S) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {C : Type} [Fintype C] [Nonempty C] {L M : SideLength}
      {v : BoundedRepulsion} {w : Interaction}
      (physical : FockSpectralTrial L (.bounded v)) (j : ℕ) (live : C → FockSpectralTrial M (.bounded v))
      (discarded : C → FockSpectralTrial M w) (localPair : C → ℝ) {β u K F N slope μ Fin Nin E neighborhood cost saved : ℝ},
      ∀ (hβ : 0 < β), βstar ≤ β → 0 < u → u ≤ β → u ≤ 1 → 1 ≤ K → u * K ^ 3 = K → M.val = 24 * K →
      (j : ℝ) ≤ N → slope + u ^ 2 ≤ μ → 0 ≤ E → 0 ≤ neighborhood → |slope| ≤ S * u →
      Summable physical.weightedSectorEnergy → (∀ c, Summable (live c).weightedSectorEnergy) →
      (∀ c, Summable (discarded c).weightedSectorEnergy) →
      (∀ n, 0 < physical.numberWeight n → F + slope * ((n : ℝ) - N) - u ^ 2 * |(n : ℝ) - N| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy ⟨n, L⟩ (.bounded v)
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩) →
      Fin - F + μ * (N - j) ≤ rescaledKineticCoefficient * E →
      physical.meanParticles + (∑ c, (live c).meanParticles) + (∑ c, (discarded c).meanParticles) = j + Nin →
      physical.rescaledFreeEnergy hβ +
        (∑ c, ((live c).rescaledFreeEnergy hβ - (live c).rescaledEnergyAboveKinetic)) +
        (∑ c, ((discarded c).rescaledFreeEnergy hβ - (discarded c).rescaledEnergyAboveKinetic)) + saved ≤
        Fin - Fintype.card C * (massiveIdealLogPartition M β u / β) - u * Nin + cost →
      rescaledKineticCoefficient * (∑ c, localPair c) ≤ saved →
      (∑' n, physical.numberWeight n * |(n : ℝ) - j|) ≤ B * ((Fintype.card C : ℝ) * K ^ 3 + neighborhood) →
      |physical.meanParticles - j| ≤ ∑' n, physical.numberWeight n * |(n : ℝ) - j| →
      cost ≤ B * u * ((Fintype.card C : ℝ) * K ^ 3 + neighborhood) →
      (∑ c, (discarded c).meanParticles) ≤ B * u ^ 3 * ((Fintype.card C : ℝ) * K ^ 3 + neighborhood) →
      (∑ c, (localPair c + (live c).massiveReferenceDefect β u)) ≤ D * (E + (Fintype.card C : ℝ) * K + u * neighborhood) := by
  obtain ⟨D, hD, hRough⟩ := exchangeCoarse_rough_le_of_localCosts hβstar (show 0 ≤ 2 * B by positivity) hS
  let κ := rescaledKineticCoefficient
  have hκ : 0 < κ := rescaledKineticCoefficient_pos
  have hκ₁ : κ ≤ 1 := by
    unfold κ rescaledKineticCoefficient
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  refine ⟨D / κ, div_nonneg hD hκ.le, ?_⟩
  intro C _ _ L M v w physical j live discarded localPair β u K F N slope μ Fin Nin E neighborhood cost saved
    hβ hβfloor hu huβ hu₁ hK hScale hM hj hμ hE hNeighborhood hSlope hPhysical hLive hDiscard hSupport hExcess hNumber
    hBalance hPair hLocal hMean hCost hScreen
  let A : ℝ := (Fintype.card C : ℝ) * K ^ 3 + neighborhood
  let dev : ℝ := ∑' n, physical.numberWeight n * |(n : ℝ) - j|
  let Ain : ℝ := -Fintype.card C * (massiveIdealLogPartition M β u / β) - u * Nin
  have hAin : Ain + u * Nin = -(Finset.univ : Finset C).card * (massiveIdealLogPartition M β u / β) := by
    simp only [Ain, Finset.card_univ]; ring
  have hD₀ : 0 ≤ ∑ c : C, (discarded c).meanParticles := Finset.sum_nonneg (fun c _ ↦
    tsum_nonneg (fun n ↦ mul_nonneg ((discarded c).numberWeight_nonneg n) (Nat.cast_nonneg _)))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hChange : |(∑ c : C, (live c).meanParticles) - Nin| ≤ 2 * B * A := by
    have hh : (∑ c : C, (live c).meanParticles) - Nin = - (physical.meanParticles - j) -
        ∑ c : C, (discarded c).meanParticles := by linarith only [hNumber]
    have h₁ : |(∑ c : C, (live c).meanParticles) - Nin| ≤ dev + ∑ c : C, (discarded c).meanParticles := by
      rw [hh]
      have h : |- (physical.meanParticles - j) - ∑ c : C, (discarded c).meanParticles| ≤
          |physical.meanParticles - j| + ∑ c : C, (discarded c).meanParticles := by
        simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hD₀] using
          abs_sub_le (-(physical.meanParticles - j)) 0 (∑ c : C, (discarded c).meanParticles)
      exact h.trans (add_le_add hMean le_rfl)
    have h₂ : B * u ^ 3 * A ≤ B * A :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB (pow_le_one₀ hu.le hu₁ (n := 3))) hA
    exact h₁.trans ((add_le_add hLocal (hScreen.trans h₂)).trans_eq (by ring))
  have hDev₀ : 0 ≤ dev := tsum_nonneg (fun n ↦ mul_nonneg (physical.numberWeight_nonneg n) (abs_nonneg _))
  have hB' : B ≤ 2 * B := by linarith
  have hL' : dev ≤ (2 * B) * A := hLocal.trans (mul_le_mul_of_nonneg_right hB' hA)
  have hC' : cost ≤ (2 * B) * u * A := hCost.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' hu.le) hA)
  have hScreen' : (∑ c : C, (discarded c).meanParticles) ≤ (2 * B) * u ^ 3 * A := hScreen.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' (pow_nonneg hu.le _)) hA)
  have hExcess' := hExcess.trans (mul_le_of_le_one_left hE hκ₁)
  have h := physical.exchangeCoarse_massiveDefect_add_saved_le_idealDiscarded j (Finset.univ : Finset C)
    live (fun _ ↦ w) discarded (localCount := dev) (cost := cost) (saved := saved)
    hβ hu huβ hj hμ hPhysical (fun c _ ↦ hLive c) (fun c _ ↦ hDiscard c) le_rfl hSupport
    hExcess' hAin hNumber (by dsimp only [Ain]; linarith only [hBalance])
  have hBudget := h.trans (hRough (Finset.univ : Finset C) M Finset.univ_nonempty hM hβfloor hu hu₁ hK hScale hE
    hDev₀ hNeighborhood hD₀ hSlope (by simpa only [Finset.card_univ, A] using hL')
    (by simpa only [Finset.card_univ, A] using hChange) (by simpa only [Finset.card_univ, A] using hC')
    (by simpa only [Finset.card_univ, A] using hScreen'))
  have hDef₀ : 0 ≤ ∑ c : C, (live c).massiveReferenceDefect β u := Finset.sum_nonneg (fun i _ ↦
    ((live i).massiveReferenceDefect_nonneg hβ hu (hLive i)))
  rw [Finset.sum_add_distrib, div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm _ κ, mul_add]
  exact ((add_le_add hPair (mul_le_of_le_one_left hDef₀ hκ₁)).trans_eq (add_comm _ _)).trans
    (by simpa only [Finset.card_univ] using hBudget)

end
end BoseEinstein
