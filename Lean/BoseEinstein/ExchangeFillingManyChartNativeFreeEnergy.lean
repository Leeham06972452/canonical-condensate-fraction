import BoseEinstein.ExchangeFillingManyChartMixedProbe

/-! Free-energy balance for the actual measured simultaneous Fock marginals. -/
namespace BoseEinstein

open MeasureTheory
open scoped BigOperators Classical InnerProductSpace
noncomputable section

variable {S A : Type} [Fintype S] [Fintype A]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The physical probe equalities, derived from the same actual occupation
column mixtures, furnish all entropy hypotheses of the simultaneous exchange. -/
theorem exchangeFillingManyChart_nativeFreeEnergy_le
    (L₀ : A → SideLength) (v₀ : A → Interaction) (input : ∀ a, FockSpectralTrial (L₀ a) (v₀ a))
    (L : S → SideLength) (v : S → Interaction) (out : ∀ s, FockSpectralTrial (L s) (v s))
    {β cost saved : ℝ} (hβ : 0 < β)
    (ψ : (∀ a, (input a).FullSpectralIndex) → ExchangeFillingOccupationAmbient
      (fun s ↦ (volume : Measure (Torus (L s))))) (hψ : Orthonormal ℂ ψ)
    (hIn : ∀ a, Summable (input a).weightedSectorEnergy) (hOut : ∀ s, Summable (out s).weightedSectorEnergy)
    (hEnergy : rescaledKineticCoefficient * (∑ s, ∑' n, (out s).weightedSectorEnergy n) + saved ≤
      rescaledKineticCoefficient * (∑ a, ∑' n, (input a).weightedSectorEnergy n) + cost)
    (hProbe : ∀ s n (u : ConfigurationL2 ⟨n, L s⟩),
      ((out s).exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
        ∑' x, (∏ a, (input a).fullSpectralWeight (x a)) * ∑' d,
          exchangeFillingGradedArmProbe (fun s ↦ (volume : Measure (Torus (L s)))) s (ψ x) n u d) :
    (∑ s, (out s).rescaledFreeEnergy hβ) + saved ≤ (∑ a, (input a).rescaledFreeEnergy hβ) + cost := by
  let μ (s : S) := (volume : Measure (Torus (L s)))
  let p (x : ∀ a, (input a).FullSpectralIndex) := ∏ a, (input a).fullSpectralWeight (x a)
  have hp (x : ∀ a, (input a).FullSpectralIndex) : 0 ≤ p x :=
    Finset.prod_nonneg (fun a _ ↦ (input a).fullSpectralWeight_nonneg (x a))
  have hP : HasSum p 1 := hasSum_exchangeFillingFiniteProductWeight _
    (fun a ↦ (input a).fullSpectralWeight_nonneg) (fun a ↦ (input a).fullSpectralWeight_hasSum)
  choose W B hCount hBasis using fun s n ↦ (out s).exists_configurationSpectralBasis n
  let I (s : S) (n : ℕ) := W s n
  let _ : ∀ s n, Countable (I s n) := fun s n ↦ hCount s n
  choose inc hInc using hBasis
  let E (s : S) : (out s).FullSpectralIndex ↪ (Σ n, I s n) :=
    ⟨fun a ↦ ⟨a.1.1, inc s a.1.1 a.1.2 a.2⟩, fun a b he ↦ by
      rcases a with ⟨⟨n, hn⟩, i⟩
      rcases b with ⟨⟨m, hm⟩, j⟩
      have hnm : n = m := congrArg Sigma.fst he
      subst m
      have hij : inc s n hn i = inc s n hn j := by
        simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using he
      have h := (inc s n hn).injective hij
      cases h
      rfl⟩
  let G := exchangeFillingOccupationBasis μ B
  refine exchangeFillingManyArms_freeEnergy_le_of_diagonals L₀ v₀ input L v out hβ G ψ hψ hIn hOut hEnergy E ?_
  intro s i
  rcases i with ⟨n, i⟩
  have hDiag := localExchangeMarginalWeight_gradedColumn μ B s ψ p hp hP.summable
    (fun a ↦ (hψ.norm_eq_one a).le) ⟨n, i⟩
  have hTS (x : ∀ a, (input a).FullSpectralIndex) := (hasSum_exchangeFillingGradedArmProbe μ B s (ψ x) n i).tsum_eq
  simp_rw [← hTS] at hDiag
  have hPhys := (out s).exchangeFillingExpectation_sectorProbe (B s) (inc s) (hInc s) ⟨n, i⟩
  refine hDiag.trans ((hProbe s n (B s n i)).symm.trans (hPhys.trans ?_))
  apply tsum_congr
  intro a
  have he : (E s) a = (⟨a.1.1, inc s a.1.1 a.1.2 a.2⟩ : Σ m, I s m) := rfl
  by_cases h : (E s) a = ⟨n, i⟩
  · rw [ite_eq_left h, ite_eq_left (he.symm.trans h)]
  · rw [ite_eq_right h, ite_eq_right (fun ht ↦ h (he.trans ht))]

end
end BoseEinstein
