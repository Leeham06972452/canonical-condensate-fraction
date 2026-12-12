import BoseEinstein.ExchangeFillingManyChartPhysicalProbe

/-! The exact mixed Fock probe of the physical occupation-arm columns. -/
namespace BoseEinstein

open MeasureTheory
open scoped Classical InnerProductSpace
noncomputable section

variable {S : Type*} [Fintype S] (L : S → SideLength)
local notation "μ" => fun s ↦ (volume : Measure (Torus (L s)))
local notation "Rest[" s "]" => ({t : S // t ≠ s} → ℕ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The mixed physical Fock expectation assembled from all actual spectator
columns gives the intrinsic native rank-one measurement in each number sector. -/
theorem exchangeFillingExpectation_eq_mixedArmProbe {J : Type} {s : S} {v : Interaction}
    (ψ : J → ExchangeFillingOccupationAmbient μ) (p : J → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hP : Summable p) (hψ : ∀ a, ‖ψ a‖ ≤ 1)
    {K : ℕ → J → Rest[s] → Type}
    (B : ∀ n a (d : Rest[s]), HilbertBasis (K n a d) ℂ
      (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ (exchangeFillingGradedArmCounts s n d) s)))
    (z : ∀ n a d, K n a d → BosonicL2 ⟨n, L s⟩)
    (hZ : ∀ n a d, Summable (fun j ↦ ‖z n a d j‖ ^ 2))
    (hCol : ∀ n a d j, (z n a d j).val = localExchangeOutputColumn
      (exchangeFillingSelectedArmWave L s (ψ a) (exchangeFillingGradedArmCounts s n d) n
        (exchangeFillingGradedArmCounts_self s n d)) (B n a d j))
    (out : FockSpectralTrial (L s) v)
    (hState : ∀ A : PeriodicBosonicFock (L s) →L[ℂ] PeriodicBosonicFock (L s),
      out.exchangeFillingExpectation A = ∑' n, ∑' ad : J × Rest[s], (p ad.1 : ℂ) *
        exchangeColumnExpectation (z n ad.1 ad.2) (exchangeFillingSectorObservable (L s) n A))
    (n : ℕ) (u : ConfigurationL2 ⟨n, L s⟩) :
    (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
      ∑' a, p a * ∑' d, exchangeFillingGradedArmProbe μ s (ψ a) n u d := by
  let A := exchangeFillingFockSectorProbe n u
  have hOther (m : ℕ) (hm : m ≠ n) :
      ∑' ad : J × Rest[s], (p ad.1 : ℂ) * exchangeColumnExpectation (z m ad.1 ad.2)
        (exchangeFillingSectorObservable (L s) m A) = 0 := by
    simp_rw [show A = exchangeFillingFockSectorProbe n u from rfl,
      exchangeColumnExpectation_eq_zero_of_otherNumber (L s) hm.symm u _ (hZ m _ _), mul_zero, tsum_zero]
  have hLocal (a : J) (d : Rest[s]) :
      exchangeColumnExpectation (z n a d) (exchangeFillingSectorObservable (L s) n A) =
        (exchangeFillingGradedArmProbe μ s (ψ a) n u d : ℂ) :=
    exchangeColumnExpectation_eq_occupationArmProbe L s (ψ a) (exchangeFillingGradedArmCounts s n d) n
      (exchangeFillingGradedArmCounts_self s n d) u (B n a d) (z n a d) (hCol n a d)
  let f (ad : J × Rest[s]) := p ad.1 * exchangeFillingGradedArmProbe μ s (ψ ad.1) n u ad.2
  have hRow (a : J) := summable_tsum_exchangeFillingGradedArmProbe_le L s (ψ a) n u
  have hRows : Summable (fun a ↦ ∑' d : Rest[s], f (a, d)) := by
    have hBound := hP.mul_right (‖u‖ ^ 2)
    apply hBound.of_nonneg_of_le
    · exact fun a ↦ tsum_nonneg fun d ↦ mul_nonneg (hp a) (sq_nonneg _)
    · intro a
      simp only [f, tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ (hp a)
      refine (hRow a).2.trans (mul_le_of_le_one_right (sq_nonneg _) ?_)
      nlinarith only [hψ a, norm_nonneg (ψ a)]
  have hf : Summable f := (summable_prod_of_nonneg (fun ad ↦ mul_nonneg (hp ad.1) (sq_nonneg _))).2
    ⟨fun a ↦ (hRow a).1.mul_left (p a), hRows⟩
  rw [hState, tsum_eq_single n]
  · change (∑' ad : J × Rest[s], (p ad.1 : ℂ) *
      exchangeColumnExpectation (z n ad.1 ad.2) (exchangeFillingSectorObservable (L s) n A)).re = _
    simp_rw [hLocal, ← Complex.ofReal_mul]
    calc
      _ = ∑' ad, f ad := Complex.reCLM.map_tsum (hf.hasSum.mapL Complex.ofRealCLM).summable
      _ = _ := by rw [hf.tsum_prod]; simp only [f, tsum_mul_left]
  · exact hOther

end
end BoseEinstein
