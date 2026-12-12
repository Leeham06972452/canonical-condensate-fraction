import BoseEinstein.ExchangeFillingManyChartGradedProbe
import BoseEinstein.ExchangeFillingManyChartFockProbeCompression
import BoseEinstein.ExchangeFillingMixedArmColumns

/-! An intrinsic native arm probe is the exact observable of its physical spectator columns. -/
namespace BoseEinstein

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace
noncomputable section

variable {S : Type*} [Fintype S]
variable (L : S → SideLength)

local notation "μ" => fun s ↦ (volume : Measure (Torus (L s)))

open private hasSum_exchangeFillingLpNorm from BoseEinstein.ExchangeFillingManyChartOccupationAmbient

/-- The actual selected occupation wave read in a prescribed matching
periodic Fock sector and its spectator coordinates. -/
def exchangeFillingSelectedArmWave (s : S) (ψ : ExchangeFillingOccupationAmbient μ)
    (k : S → ℕ) (n : ℕ) (hn : k s = n) : Lp ℂ 2
      ((volume : Measure (Configuration ⟨n, L s⟩)).prod (exchangeSectorSpectatorMeasure μ k s)) := by
  subst n
  exact exchangeSectorArmWave μ k s (ψ k)

set_option backward.isDefEq.respectTransparency false in
/-- A true physical Fock readout of the columns in a fixed occupation sector
is the intrinsic native probe by spectator Parseval. -/
theorem exchangeColumnExpectation_eq_occupationArmProbe {J : Type*}
    (s : S) (ψ : ExchangeFillingOccupationAmbient μ) (k : S → ℕ)
    (n : ℕ) (hn : k s = n) (u : ConfigurationL2 ⟨n, L s⟩)
    (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ k s)))
    (z : J → BosonicL2 ⟨n, L s⟩)
    (hCol : ∀ j, (z j).val = localExchangeOutputColumn (exchangeFillingSelectedArmWave L s ψ k n hn) (B j)) :
    exchangeColumnExpectation z (exchangeFillingSectorObservable (L s) n (exchangeFillingFockSectorProbe n u)) =
      (exchangeFillingOccupationArmProbe μ s ψ k
        (cast (congrArg (fun m : ℕ ↦ (ConfigurationL2 ⟨m, L s⟩ : Type _)) hn.symm) u) : ℂ) := by
  subst n
  let _ : CompleteSpace (BosonicL2 ⟨k s, L s⟩) :=
    (isClosed_bosonicSubmodule ⟨k s, L s⟩).isComplete.completeSpace_coe
  let f := exchangeFillingSelectedArmWave L s ψ k (k s) rfl
  have hM := hasSum_localExchangeOutputColumn_norm_sq (configurationFourierBasis ⟨k s, L s⟩) B f
  have hMass : Summable (fun j ↦ ‖z j‖ ^ 2) := hM.summable.congr (fun j ↦ by
    change ‖localExchangeOutputColumn f (B j)‖ ^ 2 = ‖(z j).val‖ ^ 2
    rw [hCol j])
  rw [exchangeColumnExpectation_apply _ hMass]
  simp_rw [inner_exchangeFillingSectorObservable_probe_same, hCol]
  have h := hasSum_localExchangeOutputColumn_probe B f u
  exact (h.mapL Complex.ofRealCLM).tsum_eq

/-- Probing a different total number annihilates a fixed column family. -/
theorem exchangeColumnExpectation_eq_zero_of_otherNumber {J : Type*}
    (L : SideLength) {n m : ℕ} (h : n ≠ m) (u : ConfigurationL2 ⟨n, L⟩)
    (z : J → BosonicL2 ⟨m, L⟩) (hZ : Summable (fun j ↦ ‖z j‖ ^ 2)) :
    exchangeColumnExpectation z (exchangeFillingSectorObservable L m (exchangeFillingFockSectorProbe n u)) = 0 := by
  let _ : CompleteSpace (BosonicL2 ⟨m, L⟩) := (isClosed_bosonicSubmodule ⟨m, L⟩).isComplete.completeSpace_coe
  rw [exchangeColumnExpectation_apply _ hZ]
  simp_rw [inner_exchangeFillingSectorObservable_probe_other h, tsum_zero]

private theorem exchangeFillingOccupationArmProbe_le (s : S) (ψ : ExchangeFillingOccupationAmbient μ)
    (k : S → ℕ) (n : ℕ) (hn : k s = n) (u : ConfigurationL2 ⟨n, L s⟩) :
    exchangeFillingOccupationArmProbe μ s ψ k
      (cast (congrArg (fun m : ℕ ↦ (ConfigurationL2 ⟨m, L s⟩ : Type _)) hn.symm) u) ≤
      ‖u‖ ^ 2 * ‖ψ k‖ ^ 2 := by
  subst n
  let f := exchangeSectorArmWave μ k s (ψ k)
  change ‖partialInnerProductL u f‖ ^ 2 ≤ _
  have h : ‖partialInnerProductL u f‖ ≤ ‖u‖ * ‖ψ k‖ := by
    calc
      _ ≤ ‖partialInnerProductL u‖ * ‖f‖ := (partialInnerProductL u).le_opNorm f
      _ ≤ ‖u‖ * ‖f‖ := mul_le_mul_of_nonneg_right (norm_partialInnerProductL_le u) (norm_nonneg f)
      _ = _ := congrArg (‖u‖ * ·) ((exchangeSectorArmWave μ k s).norm_map _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

set_option maxHeartbeats 650000 in
/-- A true Fock probe has summable nonnegative occupation readings bounded by
its operator norm times the full wave norm squared. -/
theorem summable_tsum_exchangeFillingGradedArmProbe_le (s : S) (ψ : ExchangeFillingOccupationAmbient μ)
    (n : ℕ) (u : ConfigurationL2 ⟨n, L s⟩) :
    Summable (exchangeFillingGradedArmProbe μ s ψ n u) ∧
    (∑' d, exchangeFillingGradedArmProbe μ s ψ n u d) ≤ ‖u‖ ^ 2 * ‖ψ‖ ^ 2 := by
  let e := (Equiv.piSplitAt s (fun _ : S ↦ ℕ)).symm
  let K (d : {t : S // t ≠ s} → ℕ) := exchangeFillingGradedArmCounts s n d
  have hK : Function.Injective K := fun _ _ h ↦ congrArg Prod.snd (e.injective h)
  let g (d : {t : S // t ≠ s} → ℕ) : ℝ := ‖ψ (K d)‖ ^ 2
  have hM : HasSum (fun k : S → ℕ ↦ ‖ψ k‖ ^ 2) (‖ψ‖ ^ 2) :=
    hasSum_exchangeFillingLpNorm (H := fun k ↦ ExchangeSectorL2 μ k) ψ
  have hMK : Summable g := hM.summable.comp_injective hK
  have hP (d : {t : S // t ≠ s} → ℕ) :
      exchangeFillingGradedArmProbe μ s ψ n u d ≤ ‖u‖ ^ 2 * g d :=
    exchangeFillingOccupationArmProbe_le L s ψ (K d) n (exchangeFillingGradedArmCounts_self s n d) u
  have hBound : Summable (fun d ↦ ‖u‖ ^ 2 * g d) := hMK.mul_left (‖u‖ ^ 2)
  have h : Summable (exchangeFillingGradedArmProbe μ s ψ n u) :=
    hBound.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hP
  have hReadout : (∑' d, g d) ≤ ‖ψ‖ ^ 2 := by
    calc
      _ ≤ ∑' k : S → ℕ, ‖ψ k‖ ^ 2 :=
        Summable.tsum_le_tsum_of_inj K hK (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hMK hM.summable
      _ = _ := hM.tsum_eq
  refine ⟨h, ?_⟩
  calc
    _ ≤ ∑' d, ‖u‖ ^ 2 * g d := h.tsum_le_tsum hP hBound
    _ = ‖u‖ ^ 2 * ∑' d, g d := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hReadout (sq_nonneg _)

end
end BoseEinstein
