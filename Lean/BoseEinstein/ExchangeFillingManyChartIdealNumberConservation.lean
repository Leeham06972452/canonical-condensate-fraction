import BoseEinstein.ExchangeFillingManyChartNumberConservation
import BoseEinstein.ExchangeFillingManyChartIdealWeightedNumberDeviation

/-! Exact number laws of the physical, live, and discarded canonical-ideal Gibbs outputs. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private auxiliaryPhysicalOccupationWave_apply_of_total auxiliaryPhysicalOccupationWave_apply_of_other
  from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe
open private hasSum_manyChartIdealInput_auxiliaryCount from BoseEinstein.ExchangeFillingManyChartIdealWeightedNumberDeviation

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M : SideLength} {v : Interaction} (F : ExchangeFillingNativeChartFamily C b.side M)
variable (s : SectorSpectralTrial b v)
local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide b.side M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))
local notation "Label" => ManyChartIdealInputLabel s C
local notation "Rest[" t "]" => ({j : S // j ≠ t} → ℕ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The actual measured probes supply all outgoing number weights and their
total physical-plus-auxiliary-plus-discarded conservation identity. -/
theorem manyChartIdealUpper_numberConservation (K r : ℝ) (w : BoundedRepulsion) (hb : 0 < b.particles)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (vOut : S → Interaction)
    (out : ∀ t, FockSpectralTrial (side t) (vOut t)) :
    let N (j : Label) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb
    let ψ (j : Label) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let P := manyChartIdealInputWeight (C := C) s M β u
    (∀ t n (g : ConfigurationL2 ⟨n, side t⟩), ((out t).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
      ∑' j, P j * ∑' d, exchangeFillingGradedArmProbe η t (ψ j) n g d) →
    (∀ t n, (out t).numberWeight n = ∑' jd : Label × Rest[t], P jd.1 *
      ‖ψ jd.1 (exchangeFillingGradedArmCounts t n jd.2)‖ ^ 2) ∧
    (out none).meanParticles + (∑ c : C, (out (some (c, false))).meanParticles) +
      (∑ c : C, (out (some (c, true))).meanParticles) = (b.particles : ℝ) +
      (Fintype.card C : ℝ) * (∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)) := by
  intro N W ψ P hProbe
  have hP₀ := manyChartIdealInputWeight_nonneg (C := C) s M β u
  have hP := manyChartIdealInputWeight_hasSum (C := C) s M hβ hu
  have hNorm (j : Label) : ‖ψ j‖ = 1 := (norm_auxiliaryPhysicalOccupationWave (N j) (W j)).trans
    (norm_manyChartIdealUpperOutput F K r s w hb j)
  have hOutside (j : Label) (k : S → ℕ) (hk : ∑ t, k t ≠ N j) : ψ j k = 0 :=
    auxiliaryPhysicalOccupationWave_apply_of_other (N j) (W j) k hk
  have hBos (j : Label) (k : S → ℕ) : ψ j k ∈ exchangeBosonicSector η k := by
    by_cases hk : (∑ t, k t) = N j
    · let x : ExchangeOccupations S (Fintype.card (Fin (N j))) := ⟨k, hk.trans (Fintype.card_fin _).symm⟩
      have h := auxiliaryPhysicalOccupationWave_apply_of_total (N j) (W j) x
      exact h ▸ physicalOutputSectorWave_mem_bosonic k (W j x)
    · rw [hOutside j k hk]
      exact Submodule.zero_mem _
  have hNumber (t : S) (n : ℕ) : (out t).numberWeight n = ∑' jd : Label × Rest[t], P jd.1 *
      ‖ψ jd.1 (exchangeFillingGradedArmCounts t n jd.2)‖ ^ 2 :=
    numberWeight_eq_exchangeFillingGradedArmMass side t (out t) ψ P hP₀ hP.summable (fun j ↦ (hNorm j).le) hBos
      (I := fun nd ↦ finiteMeasureL2BasisIndex (exchangeSectorSpectatorMeasure η (exchangeFillingGradedArmCounts t nd.1 nd.2) t))
      (fun m d ↦ manyChartPhysicalSpectatorBasis (L := b.side) (M := M) (exchangeFillingGradedArmCounts t m d) t) (hProbe t) n
  refine ⟨hNumber, ?_⟩
  have hN (j : Label) : (N j : ℝ) = b.particles + ∑ c, (idealExchangeInputNumber (j.2 c) : ℝ) := by
    rw [show N j = _ from manyChartIdealInputLastLabel_add_one hb j.2, manyChartIdealInputTotalNumber_eq,
      Nat.cast_add, Nat.cast_sum]
  have hOccSum := hasSum_manyChartIdealInput_auxiliaryCount (C := C) (M := M) s hβ hu
  have hIn : HasSum (fun j ↦ P j * (N j : ℝ)) ((b.particles : ℝ) +
      (Fintype.card C : ℝ) * (∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ))) := by
    have h := (hP.mul_right (b.particles : ℝ)).add hOccSum
    apply (show HasSum (fun j ↦ P j * (b.particles : ℝ) + P j * ∑ c, (idealExchangeInputNumber (j.2 c) : ℝ)) _ from by
      simpa only [one_mul] using h).congr_fun
    intro j
    rw [hN, mul_add]
  have h := (sum_meanParticles_eq_exchangeFillingInputTotal side vOut out ψ P hP₀ hNorm N hOutside hIn.summable hNumber).trans hIn.tsum_eq
  simpa only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib, add_assoc, add_comm, add_left_comm] using h

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
