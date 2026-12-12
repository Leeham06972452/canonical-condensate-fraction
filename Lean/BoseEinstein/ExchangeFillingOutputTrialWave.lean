import BoseEinstein.ExchangeFillingSpectralOutputWave
import BoseEinstein.ScatteringTrialDensityMatrixSector

/-!
# Fock spectral trials from the physical columns of the exchange

Each particle-number sector is diagonalized in its own physical form
domain. The original column masses give the number law, and the
weighted spectral energies agree exactly with the column energies.
-/

namespace BoseEinstein

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

open private scatteringTrialSectorWaveSynthesis_compact from BoseEinstein.ScatteringTrialDensityMatrixSector

/-- Diagonalize the output columns sector by sector. Empty sectors have
zero number weight. The exposed number weights are the original traces. -/
def exchangeFillingFockOfColumns {L : SideLength} {v : Interaction} {C : ℕ → Type}
    (u : ∀ n, C n → hilbertFormDomain ⟨n, L⟩ v)
    (hu : ∀ n, Summable (fun i ↦ ‖u n i‖ ^ 2))
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (u n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (u n) * (n : ℝ))) :
    FockSpectralTrial L v where
  numberWeight n := scatteringTrialSectorMass (u n)
  numberWeight_nonneg _n := tsum_nonneg (fun _ ↦ sq_nonneg _)
  numberWeight_sum := hMass
  number_summable := hNumber
  sector n hn := scatteringTrialSectorSpectralTrial (u n) (hu n) hn

/-- Replacing the column description by its spectrum preserves the full
sector energy, including the case in which all columns vanish. -/
theorem exchangeFillingFockOfColumns_weightedSectorEnergy {L : SideLength} {v : Interaction}
    {C : ℕ → Type} (u : ∀ n, C n → hilbertFormDomain ⟨n, L⟩ v)
    (hu : ∀ n, Summable (fun i ↦ ‖u n i‖ ^ 2))
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (u n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (u n) * (n : ℝ))) (n : ℕ) :
    (exchangeFillingFockOfColumns u hu hMass hNumber).weightedSectorEnergy n =
      ∑' i, quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩ (u n i).val) := by
  let b : Box := ⟨n, L⟩
  let m := scatteringTrialSectorMass (u n)
  change (if hm : 0 < m then m * (scatteringTrialSectorSpectralTrial (u n) (hu n) hm).energy
    else 0) = _
  by_cases hm : 0 < m
  · rw [dite_eq_left hm]
    rw [scatteringTrialSectorSpectralTrial_energy]
    change m * ((∑' i, quadraticEnergy b v (hilbertJetEquiv b (u n i).val)) / m) = _
    field_simp [hm.ne']
    rfl
  · rw [dite_eq_right hm]
    have hm_nonneg : 0 ≤ m :=
      tsum_nonneg fun i : C n ↦ sq_nonneg ‖formEmbedding b v (u n i)‖
    have hm0 : m = 0 := le_antisymm (le_of_not_gt hm) hm_nonneg
    have hSum : HasSum (fun i ↦ ‖formEmbedding b v (u n i)‖ ^ 2) m :=
      (scatteringTrial_summable_map_normSq _ (hu n) (formEmbedding b v)).hasSum
    have hZero (i : C n) : u n i = 0 := by
      have hi := le_hasSum hSum i (fun j _ ↦ sq_nonneg ‖formEmbedding b v (u n j)‖)
      rw [hm0] at hi
      have hz : ‖formEmbedding b v (u n i)‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg ‖formEmbedding b v (u n i)‖))
      exact formEmbedding_injective b v (by simpa only [map_zero] using norm_eq_zero.mp hz)
    simp only [hZero, Submodule.coe_zero, map_zero]
    simp [quadraticEnergy]

set_option maxHeartbeats 900000 in
/-- On any bounded sector observable the normalized spectrum gives exactly
the original column expectation divided by its sector trace. -/
theorem exchangeFillingSectorTrial_expectation {b : Box} {v : Interaction} {C : Type}
    (u : C → hilbertFormDomain b v) (hu : Summable (fun i ↦ ‖u i‖ ^ 2))
    (hMass : 0 < scatteringTrialSectorMass u) (A : BosonicL2 b →L[ℂ] BosonicL2 b) :
    let S := scatteringTrialSectorSpectralTrial u hu hMass
    (scatteringTrialSectorMass u : ℂ) * mixedLocalExpectation S.weight (formEmbedding b v ∘ S.state) A =
      exchangeColumnExpectation (formEmbedding b v ∘ u) A := by
  let J := formEmbedding b v
  let m := scatteringTrialSectorMass u
  let S := scatteringTrialSectorSpectralTrial u hu hMass
  let r (i : S.Index) := scatteringTrialEigenvalue i
  let e := J ∘ S.state
  have hSpectral : exchangeColumnExpectation (J ∘ u) = mixedLocalExpectation r e :=
    exchangeColumnExpectation_eq_spectralForm J (formEmbedding_injective b v) u hu
      (scatteringTrialSectorWaveSynthesis_compact u hu)
  have hr (i : S.Index) : 0 ≤ r i := (scatteringTrialEigenvalue_pos _
    (scatteringTrialSectorWaveSynthesis_compact u hu) i).le
  have hrS : Summable r := (scatteringTrialSectorEigenvalue_hasSum u hu).summable
  have he (i : S.Index) : ‖e i‖ ≤ 1 := (S.orthonormal_state.norm_eq_one i).le
  change (m : ℂ) * mixedLocalExpectation S.weight e A = exchangeColumnExpectation (J ∘ u) A
  rw [hSpectral, mixedLocalExpectation_apply _ _ S.weight_nonneg S.weight_sum.summable he,
    mixedLocalExpectation_apply _ _ hr hrS he, ← tsum_mul_left]
  apply tsum_congr
  intro i
  change (m : ℂ) * (((r i / m : ℝ) : ℂ) * ⟪e i, A (e i)⟫_ℂ) =
    (r i : ℂ) * ⟪e i, A (e i)⟫_ℂ
  rw [Complex.ofReal_div, ← mul_assoc, mul_comm (m : ℂ), div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr hMass.ne')]

/-- An actual position partial trace has the spectral description given by
its form-domain columns, tested on observables that preserve the bosonic
sector. The sector trace is included on the spectral side. -/
theorem exchangeFillingSectorTrial_eq_partialTrace {b : Box} {v : Interaction} {Y I J : Type}
    [MeasurableSpace Y] [Countable I] {ν : Measure Y} [IsFiniteMeasure ν]
    (posBasis : HilbertBasis I ℂ (ConfigurationL2 b)) (spectatorBasis : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν))
    (u : J → hilbertFormDomain b v) (hu : Summable (fun i ↦ ‖u i‖ ^ 2))
    (hMass : 0 < scatteringTrialSectorMass u)
    (hColumn : ∀ i, (formEmbedding b v (u i)).val = localExchangeOutputColumn f (spectatorBasis i))
    (A : BosonicL2 b →L[ℂ] BosonicL2 b) (M : ConfigurationL2 b →L[ℂ] ConfigurationL2 b)
    (hA : ∀ ψ, (A ψ).val = M ψ.val) :
    let S := scatteringTrialSectorSpectralTrial u hu hMass
    (scatteringTrialSectorMass u : ℂ) * mixedLocalExpectation S.weight (formEmbedding b v ∘ S.state) A =
      localExchangeOutputMarginal spectatorBasis f M := by
  dsimp only
  rw [exchangeFillingSectorTrial_expectation, localExchangeOutputMarginal_apply posBasis]
  have hU : Summable (fun i ↦ ‖(formEmbedding b v ∘ u) i‖ ^ 2) :=
    scatteringTrial_summable_map_normSq u hu (formEmbedding b v)
  rw [exchangeColumnExpectation_apply (formEmbedding b v ∘ u) hU]
  apply tsum_congr
  intro i
  change ⟪(formEmbedding b v (u i)).val, (A (formEmbedding b v (u i))).val⟫_ℂ = _
  rw [hA, hColumn]

end
end BoseEinstein
