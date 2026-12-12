import BoseEinstein.ExchangeFillingManyChartDiagonalBalance
import BoseEinstein.ExchangeFillingAuxiliaryRealizationWave

/-! The actual reduced Fock rank-one observable and its completed spectral weights. -/
namespace BoseEinstein

open MeasureTheory
open scoped Classical InnerProductSpace
noncomputable section

private def exchangeFillingFockSectorCoefficient {L : SideLength} (n : ℕ) (u : ConfigurationL2 ⟨n, L⟩) :
    PeriodicBosonicFock L →L[ℂ] ℂ :=
  (innerSL ℂ u).comp (((bosonicSubmodule ⟨n, L⟩).subtypeₗᵢ.toContinuousLinearMap).comp
    (lp.evalCLM ℂ (fun m : ℕ ↦ BosonicL2 ⟨m, L⟩) 2 n))

/-- Probe one position wave in one exact number sector of the actual Fock output. -/
def exchangeFillingFockSectorProbe {L : SideLength} (n : ℕ) (u : ConfigurationL2 ⟨n, L⟩) :
    PeriodicBosonicFock L →L[ℂ] PeriodicBosonicFock L :=
  let a := exchangeFillingFockSectorCoefficient n u
  a.adjoint.comp a

theorem inner_exchangeFillingFockSectorProbe {L : SideLength} (n : ℕ) (u : ConfigurationL2 ⟨n, L⟩)
    (x : PeriodicBosonicFock L) :
    ⟪x, exchangeFillingFockSectorProbe n u x⟫_ℂ = (‖⟪u, (x n).val⟫_ℂ‖ ^ 2 : ℝ) := by
  let a := exchangeFillingFockSectorCoefficient n u
  change ⟪x, a.adjoint (a x)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  have ha : a x = ⟪u, (x n).val⟫_ℂ := rfl
  have h : ⟪a x, a x⟫_ℂ = (‖a x‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (a x)
  exact h.trans (congrArg (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) ha)

set_option backward.isDefEq.respectTransparency false in
/-- At a completed configuration-basis coordinate the actual reduced Fock
probe sees the corresponding eigenvalue, or zero on every unused direction. -/
theorem FockSpectralTrial.exchangeFillingExpectation_sectorProbe {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {I : ℕ → Type*}
    (B : ∀ n, HilbertBasis (I n) ℂ (ConfigurationL2 ⟨n, L⟩))
    (inc : ∀ n (h : 0 < s.numberWeight n), (s.sector n h).Index ↪ I n)
    (hB : ∀ n (h : 0 < s.numberWeight n) a,
      B n (inc n h a) = (formEmbedding ⟨n, L⟩ v ((s.sector n h).state a)).val)
    (i : Σ n, I n) :
    (s.exchangeFillingExpectation (exchangeFillingFockSectorProbe i.1 (B i.1 i.2))).re =
      ∑' a : s.FullSpectralIndex,
        if (⟨a.1.1, inc a.1.1 a.1.2 a.2⟩ : Σ n, I n) = i then s.fullSpectralWeight a else 0 := by
  let g (a : s.FullSpectralIndex) :=
    if (⟨a.1.1, inc a.1.1 a.1.2 a.2⟩ : Σ n, I n) = i then s.fullSpectralWeight a else 0
  have hg : Summable g := s.fullSpectralWeight_hasSum.summable.of_nonneg_of_le
    (fun a ↦ by by_cases h : (⟨a.1.1, inc a.1.1 a.1.2 a.2⟩ : Σ n, I n) = i <;> simp [g, h, s.fullSpectralWeight_nonneg])
    (fun a ↦ by by_cases h : (⟨a.1.1, inc a.1.1 a.1.2 a.2⟩ : Σ n, I n) = i <;> simp [g, h, s.fullSpectralWeight_nonneg])
  unfold FockSpectralTrial.exchangeFillingExpectation
  rw [mixedLocalExpectation_apply _ _ s.fullSpectralWeight_nonneg s.fullSpectralWeight_hasSum.summable
    (fun a ↦ (s.orthonormal_fullSpectralVector.norm_eq_one a).le)]
  have hTerm (a : s.FullSpectralIndex) : (s.fullSpectralWeight a : ℂ) *
      ⟪s.fullSpectralVector a, exchangeFillingFockSectorProbe i.1 (B i.1 i.2) (s.fullSpectralVector a)⟫_ℂ =
        (g a : ℂ) := by
    rw [inner_exchangeFillingFockSectorProbe, ← Complex.ofReal_mul]
    rcases i with ⟨n, j⟩
    by_cases h : n = a.1.1
    · subst n
      simp only [FockSpectralTrial.fullSpectralVector, lp.single_apply_self, ← hB,
        orthonormal_iff_ite.mp (B a.1.1).orthonormal, g, Sigma.mk.injEq, heq_eq_eq, true_and]
      by_cases ha : inc a.1.1 a.1.2 a.2 = j
      · simp [ha]
      · simp [ha, Ne.symm ha]
    · have ha : (⟨a.1.1, inc a.1.1 a.1.2 a.2⟩ : Σ m, I m) ≠ ⟨n, j⟩ :=
        fun e ↦ h (congrArg Sigma.fst e).symm
      simp only [FockSpectralTrial.fullSpectralVector, lp.single_apply_ne _ _ _ h, g, ite_eq_right ha]
      change ((s.fullSpectralWeight a * ‖⟪B n j, (0 : ConfigurationL2 ⟨n, L⟩)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = 0
      simp
  simp_rw [hTerm]
  exact Complex.reCLM.map_tsum (hg.hasSum.mapL Complex.ofRealCLM).summable

end
end BoseEinstein
