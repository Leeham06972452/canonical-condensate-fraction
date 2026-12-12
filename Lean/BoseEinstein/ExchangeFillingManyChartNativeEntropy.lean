import BoseEinstein.ExchangeFillingManyChartNativeFreeEnergy

/-! The canonical measured output entropy applies to any incident orthonormal spectrum. -/
namespace BoseEinstein

open MeasureTheory
open scoped BigOperators Classical InnerProductSpace
noncomputable section

variable {S J : Type} [Fintype S]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1450000 in
/-- Intrinsic rank-one measurements of the true physical marginals control
the entropy at arbitrary incident spectral weights. -/
theorem exchangeFillingManyChart_nativeEntropy_le (L : S → SideLength) (v : S → Interaction)
    (out : ∀ s, FockSpectralTrial (L s) (v s)) (T : Temperature)
    (ψ : J → ExchangeFillingOccupationAmbient (fun s ↦ (volume : Measure (Torus (L s)))))
    (hψ : Orthonormal ℂ ψ) (p : J → ℝ) (hp : ∀ a, 0 ≤ p a) (hP : HasSum p 1)
    (hE : Summable (fun a ↦ Real.negMulLog (p a))) (hOut : ∀ s, Summable (out s).weightedSectorEnergy)
    (hProbe : ∀ s n (u : ConfigurationL2 ⟨n, L s⟩),
      ((out s).exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
        ∑' x, p x * ∑' d, exchangeFillingGradedArmProbe (fun s ↦ (volume : Measure (Torus (L s)))) s (ψ x) n u d) :
    (∑' a, Real.negMulLog (p a)) ≤ ∑ s, (out s).entropy := by
  let μ (s : S) := (volume : Measure (Torus (L s)))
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
      have hij : inc s n hn i = inc s n hn j := by simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using he
      have h := (inc s n hn).injective hij
      cases h
      rfl⟩
  let G := exchangeFillingOccupationBasis μ B
  refine exchangeFillingManyArms_entropy_le_of_diagonals L v out T G ψ hψ p hp hP hE hOut E ?_
  intro s i
  rcases i with ⟨n, i⟩
  have hDiag := localExchangeMarginalWeight_gradedColumn μ B s ψ p hp hP.summable
    (fun a ↦ (hψ.norm_eq_one a).le) ⟨n, i⟩
  have hTS (x : J) := (hasSum_exchangeFillingGradedArmProbe μ B s (ψ x) n i).tsum_eq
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
