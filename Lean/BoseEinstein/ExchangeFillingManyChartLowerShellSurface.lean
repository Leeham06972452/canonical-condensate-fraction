import BoseEinstein.ExchangeFillingManyChartLowerGibbsNumber
import BoseEinstein.ExchangeFillingCombinedCollar

/-! Surface-order control of the stationary auxiliary contribution to the lower number gap. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

variable {C : Type*} {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

private theorem mem_lowerCollar_of_mem_cube_of_not_mem_inset {H K : ℝ} {x : Fin 3 → ℝ}
    (hCube : x ∈ localHalfOpenCube 0 H) (hOutside : x ∉ localExchangeInset H (3 * K)) :
    x ∈ canonicalExchangeCollar H 0 (3 * K) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨h₀, hH⟩ := hCube i hi
    exact ⟨by simpa only [Pi.zero_apply] using h₀, by simpa only [Pi.zero_apply, zero_add, sub_zero] using hH.le⟩
  · by_contra h
    push Not at h
    exact hOutside (fun i _ ↦ ⟨(h i).1.le, (h i).2.le⟩)

/-- The physical part of the gap uses only the genuine lower rotation collar. -/
theorem lowerPhysicalShellRegion_subset_collar (H K : ℝ) (c : C) :
    F.lowerPhysicalShellRegion H K c ⊆ localExchangeLift L (F.physicalOrigin c) ⁻¹'
      canonicalExchangeCollar H 0 (3 * K) := by
  intro x hx
  exact mem_lowerCollar_of_mem_cube_of_not_mem_inset hx.1 hx.2

/-- When the auxiliary is the actual chart-sized torus, its whole omitted
region is a surface collar in lifted coordinates. -/
theorem lowerAuxiliaryShellRegion_subset_collar (K : ℝ) (c : C) :
    F.lowerAuxiliaryShellRegion M.val K c ⊆ localExchangeLift M (F.auxiliaryOrigin c) ⁻¹'
      canonicalExchangeCollar M.val 0 (3 * K) := by
  intro x hx
  have hCube : localExchangeLift M (F.auxiliaryOrigin c) x ∈ localHalfOpenCube 0 M.val := by
    intro i _
    simpa only [localExchangeLift, localTorusPositionLift, Pi.zero_apply, zero_add] using
      liftedCoordinate_mem_Ico M ((x - F.auxiliaryOrigin c) i)
  exact mem_lowerCollar_of_mem_cube_of_not_mem_inset hCube hx

/-- The chart-sized auxiliary shell count scales as area times collar width. -/
theorem lintegral_lowerAuxiliaryShell_le_density_surface (c : C) {v : Interaction}
    (s : FockSpectralTrial M v) (hStat : s.translationInvariantSpatialMeans)
    {K A : ℝ} (hK : 0 < K) (hKM : K ≤ M.val) (hA : 0 ≤ A) (hDensity : s.meanParticles / M.val ^ 3 ≤ A) :
    (∫⁻ z, localExchangePositionCount (F.lowerAuxiliaryShellRegion M.val K c) z ∂s.exchangePositionMeasure) ≤
      ENNReal.ofReal (378 * A * M.val ^ 2 * K) := by
  let R := F.lowerAuxiliaryShellRegion M.val K c
  let Q := localExchangeLift M (F.auxiliaryOrigin c) ⁻¹' canonicalExchangeCollar M.val 0 (3 * K)
  have hRegion : exchangeFillingCollarRegion ({()} : Finset Unit) M (fun _ ↦ F.auxiliaryOrigin c) M.val 0 (3 * K) = Q := by
    ext x
    simp [exchangeFillingCollarRegion, Q]
  have hV := volume_real_exchangeFillingCollarRegion_le ({()} : Finset Unit) M 0
    (fun _ ↦ F.auxiliaryOrigin c) hK hKM hKM (show (0 : ℝ) ≤ 0 from le_rfl) (by linarith : 3 * K ≤ 5 * K)
  simp only [hRegion, Finset.card_singleton, Nat.cast_one, one_mul] at hV
  have hCap : (volume : Measure (Torus M)) R ≤ ENNReal.ofReal (378 * (M.val ^ 2 * K)) := by
    refine (measure_mono (F.lowerAuxiliaryShellRegion_subset_collar K c)).trans ?_
    exact (le_of_eq (ENNReal.ofReal_toReal (measure_ne_top volume Q)).symm).trans (ENNReal.ofReal_le_ofReal hV)
  rw [s.lintegral_exchangePositionCount_eq hStat (F.measurableSet_lowerAuxiliaryShellRegion M.val K c)]
  calc
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (378 * (M.val ^ 2 * K)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hDensity) hCap
    _ = _ := by rw [← ENNReal.ofReal_mul hA]; congr 1; ring

variable {D : Type} [Fintype D] [DecidableEq D] [MeasurableSpace D] [MeasurableSingletonClass D]

/-- In the lower chart-sized auxiliary, only a surface contribution enters the
two-sided comparison with the original Gibbs physical chart population. -/
theorem nativeGibbsLowerLiveMean_numberGap_le_physicalShell_add_surface
    (F : ExchangeFillingNativeChartFamily D L M) (v : Option D → Interaction)
    (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))
    {K A : ℝ} (hK : 0 < K) (hKM : K ≤ M.val) (hF : F.IsCanonicalLower M.val K) (r : ℝ) (c : D)
    (hStat : (input (some c)).translationInvariantSpatialMeans) (hA : 0 ≤ A)
    (hDensity : (input (some c)).meanParticles / M.val ^ 3 ≤ A) :
    let N := F.nativeGibbsLowerLiveMean v input M.val K r c
    let P := ∫⁻ z, localExchangePositionCount (localExchangeCell L (F.physicalOrigin c) M.val) z
      ∂(input none).exchangePositionMeasure
    let B := (∫⁻ z, localExchangePositionCount (F.lowerPhysicalShellRegion M.val K c) z ∂(input none).exchangePositionMeasure) +
      ENNReal.ofReal (378 * A * M.val ^ 2 * K)
    N ≤ P + B ∧ P ≤ N + B := by
  intro N P B
  have hLocal := F.nativeGibbsLowerLiveMean_numberGap_le_shell v input hK hF r c
  dsimp only at hLocal
  have hS := F.lintegral_lowerAuxiliaryShell_le_density_surface c (input (some c)) hStat hK hKM hA hDensity
  have hBound := add_le_add (show (∫⁻ z, localExchangePositionCount (F.lowerPhysicalShellRegion M.val K c) z
    ∂(input none).exchangePositionMeasure) ≤ _ from le_rfl) hS
  exact ⟨hLocal.1.trans (add_le_add le_rfl hBound), hLocal.2.trans (add_le_add le_rfl hBound)⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
