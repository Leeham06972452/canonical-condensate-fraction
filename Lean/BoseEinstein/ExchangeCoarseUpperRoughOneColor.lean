import BoseEinstein.ExchangeCoarseIdealDiscardedBalance

/-! The rough one-color estimate with the actual conserved mean and local costs. -/
namespace BoseEinstein

open MeasureTheory Set
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 2100000 in
/-- Conservation and the local physical number deviation give the auxiliary
mean drift needed by the ideal-discarded rough bound. -/
theorem exists_exchangeCoarseUpper_roughOneColor {βstar B S : ℝ}
    (hβstar : 0 < βstar) (hB : 0 ≤ B) (hS : 0 ≤ S) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {C : Type} [Fintype C] [Nonempty C] {L M a : SideLength} {v w : Interaction}
      (physical : FockSpectralTrial L (.hardSphere a)) (j : ℕ) (live : C → FockSpectralTrial M v)
      (discarded : C → FockSpectralTrial M w) {β u K F N slope μ Fin Nin E neighborhood cost : ℝ},
      ∀ (hβ : 0 < β), βstar ≤ β → 0 < u → u ≤ β → u ≤ 1 → 1 ≤ K → u * K ^ 3 = K → M.val = 24 * K →
      (j : ℝ) ≤ N → slope + u ^ 2 ≤ μ → 0 ≤ E → 0 ≤ neighborhood → |slope| ≤ S * u →
      Summable physical.weightedSectorEnergy → (∀ c, Summable (live c).weightedSectorEnergy) →
      (∀ c, Summable (discarded c).weightedSectorEnergy) →
      (∀ n, 0 < physical.numberWeight n → F + slope * ((n : ℝ) - N) - u ^ 2 * |(n : ℝ) - N| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy ⟨n, L⟩ (.hardSphere a)
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩) →
      Fin - F + μ * (N - j) ≤ rescaledKineticCoefficient * E →
      physical.meanParticles + (∑ c, (live c).meanParticles) + (∑ c, (discarded c).meanParticles) = j + Nin →
      physical.rescaledFreeEnergy hβ +
        (∑ c, ((live c).rescaledFreeEnergy hβ - (live c).rescaledEnergyAboveKinetic)) +
        (∑ c, ((discarded c).rescaledFreeEnergy hβ - (discarded c).rescaledEnergyAboveKinetic)) ≤
        Fin - Fintype.card C * (massiveIdealLogPartition M β u / β) - u * Nin + cost →
      (∑' n, physical.numberWeight n * |(n : ℝ) - j|) ≤ B * ((Fintype.card C : ℝ) * K ^ 3 + neighborhood) →
      |physical.meanParticles - j| ≤ ∑' n, physical.numberWeight n * |(n : ℝ) - j| →
      cost ≤ B * u * ((Fintype.card C : ℝ) * K ^ 3 + neighborhood) →
      (∑ c, (discarded c).meanParticles) ≤ B * u ^ 3 * ((Fintype.card C : ℝ) * K ^ 3 + neighborhood) →
      (∑ c, (live c).massiveReferenceDefect β u) ≤ D * (E + (Fintype.card C : ℝ) * K + u * neighborhood) := by
  obtain ⟨D, hD, hRough⟩ := exists_exchangeCoarseHardSphereComparisonDefect_le_of_idealDiscardedBalance hβstar
    (show 0 ≤ 2 * B by positivity) hS
  refine ⟨D, hD, ?_⟩
  intro C _ _ L M a v w physical j live discarded β u K F N slope μ Fin Nin E neighborhood cost hβ hβfloor
    hu huβ hu₁ hK hScale hM hj hμ hE hNeighborhood hSlope hPhysical hLive hDiscard hSupport hExcess hNumber
    hBalance hLocal hMean hCost hScreen
  let A : ℝ := (Fintype.card C : ℝ) * K ^ 3 + neighborhood
  let dev : ℝ := ∑' n, physical.numberWeight n * |(n : ℝ) - j|
  let Ain : ℝ := -Fintype.card C * (massiveIdealLogPartition M β u / β) - u * Nin
  have hAin : Ain + u * Nin = -(Finset.univ : Finset C).card * (massiveIdealLogPartition M β u / β) := by
    simp only [Ain, Finset.card_univ]
    ring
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
  have hFinal := hRough physical j (Finset.univ : Finset C) live (fun _ ↦ 0) (fun _ ↦ w) discarded
    (F := F) (N := N) (slope := slope) (μ := μ) (Fin := Fin) (Ain := Ain) (Nin := Nin) (E := E)
    (localCount := dev) (neighborhood := neighborhood) (cost := cost) (saved := 0) hβ hβfloor hu huβ hu₁ hK hScale hM
    Finset.univ_nonempty hj hμ hE hPhysical (fun c _ ↦ hLive c) (fun c _ ↦ hDiscard c) le_rfl hSupport hExcess
    hAin hNumber (by dsimp only [Ain]; linarith only [hBalance]) (by simp only [Finset.sum_const_zero, le_refl])
    hDev₀ hNeighborhood hD₀ hSlope (by simpa only [Finset.card_univ, A] using hL')
    (by simpa only [Finset.card_univ, A] using hChange) (by simpa only [Finset.card_univ, A] using hC')
    (by simpa only [Finset.card_univ, A] using hScreen')
  simpa only [zero_add, Finset.card_univ] using hFinal

end
end BoseEinstein
