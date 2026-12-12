import BoseEinstein.ExchangeFillingManyChartOutputSpectrum
import BoseEinstein.ExchangeFillingManyChartNativeNumberLaw

/-! Identify each tagged occupation arm with its actual periodic output torus. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped BigOperators Classical ENNReal InnerProductSpace
noncomputable section

open private hasSum_exchangeFillingLpNorm from BoseEinstein.ExchangeFillingManyChartOccupationAmbient

variable {C : Type} [Fintype C] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

/-- The original physical length and each output auxiliary length. -/
def outputSpeciesSide (L M : SideLength) : S → SideLength
  | none => L
  | some _ => M

local notation "η" => fun s : S ↦ (volume : Measure (Torus (outputSpeciesSide L M s)))

/-- Identical torus coordinates, with their physical side length made explicit in the type. -/
def outputSpeciesTorusEquiv (s : S) : outputTorus L M s ≃ᵐ Torus (outputSpeciesSide L M s) := by
  cases s <;> exact MeasurableEquiv.refl _

omit [Fintype C] in
theorem measurePreserving_outputSpeciesTorusEquiv (s : S) :
    MeasurePreserving (outputSpeciesTorusEquiv s) (μ s) (η s) := by
  cases s <;> exact MeasurePreserving.id _

/-- The genuinely identical labelled positions in an exact occupation block. -/
def physicalOutputSectorEquiv (k : S → ℕ) :
    ExchangeSectorPositions (outputTorus L M) k ≃ᵐ ExchangeSectorPositions (fun s ↦ Torus (outputSpeciesSide L M s)) k :=
  MeasurableEquiv.piCongrRight (fun s ↦ MeasurableEquiv.piCongrRight (fun _ : Fin (k s) ↦ outputSpeciesTorusEquiv s))

theorem measurePreserving_physicalOutputSectorEquiv (k : S → ℕ) :
    MeasurePreserving (physicalOutputSectorEquiv (L := L) (M := M) k) (exchangeSectorMeasure μ k)
      (exchangeSectorMeasure η k) :=
  measurePreserving_pi _ _ (fun s ↦ measurePreserving_pi _ _ (fun _ ↦ measurePreserving_outputSpeciesTorusEquiv s))

/-- The actual occupation-sector wave in physical side-length coordinates. -/
def physicalOutputSectorWave (k : S → ℕ) : ExchangeSectorL2 μ k →ₗᵢ[ℂ] ExchangeSectorL2 η k :=
  Lp.compMeasurePreservingₗᵢ ℂ _ ((measurePreserving_physicalOutputSectorEquiv k).symm (physicalOutputSectorEquiv k))

set_option maxHeartbeats 900000 in
/-- The physical side-length identification preserves the full occupation Fock norm. -/
def physicalOutputOccupationWave : ExchangeFillingOccupationAmbient μ →ₗᵢ[ℂ] ExchangeFillingOccupationAmbient η := by
  let A (k : S → ℕ) := (physicalOutputSectorWave (L := L) (M := M) k).toContinuousLinearMap
  let T : ExchangeFillingOccupationAmbient μ →L[ℂ] ExchangeFillingOccupationAmbient η :=
    lp.mapCLM 2 A zero_le_one (fun k ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u ↦ by simp [A]))
  refine ⟨T.toLinearMap, fun ψ ↦ ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have hIn : HasSum (fun k : S → ℕ ↦ ‖ψ k‖ ^ 2) (‖ψ‖ ^ 2) :=
    hasSum_exchangeFillingLpNorm (H := fun k ↦ ExchangeSectorL2 μ k) ψ
  have hOut : HasSum (fun k : S → ℕ ↦ ‖T ψ k‖ ^ 2) (‖T ψ‖ ^ 2) :=
    hasSum_exchangeFillingLpNorm (H := fun k ↦ ExchangeSectorL2 η k) (T ψ)
  exact (hOut.congr_fun fun k ↦ by
    change ‖ψ k‖ ^ 2 = ‖physicalOutputSectorWave k (ψ k)‖ ^ 2
    rw [LinearIsometry.norm_map]).unique hIn

theorem physicalOutputOccupationWave_apply (ψ : ExchangeFillingOccupationAmbient μ) (k : S → ℕ) :
    physicalOutputOccupationWave ψ k = physicalOutputSectorWave k (ψ k) := rfl

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
