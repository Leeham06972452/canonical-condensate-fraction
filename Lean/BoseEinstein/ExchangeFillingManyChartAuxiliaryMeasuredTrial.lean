import BoseEinstein.ExchangeFillingManyChartAuxiliaryDiagonal
import BoseEinstein.ExchangeFillingManyChartAuxiliaryProbeGridTrial
import BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe

/-! Exact coarse and entropy tests on one actual measured auxiliary trial. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Filter Set
open scoped Classical ENNReal BigOperators

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Torus (outputSpeciesSide L M s)))

set_option maxHeartbeats 3000000 in
/-- Exact count, zero local comparison energy, finite full energy and all
intrinsic physical Fock probes of the same genuine auxiliary marginal. -/
theorem exists_auxiliaryMixedGridTrial_with_physicalProbes
    (c : C) {I : Type} (N : I → ℕ) (p : I → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (hN : Summable (fun i ↦ p i * (N i : ℝ))) (hN₂ : Summable (fun i ↦ p i * (N i : ℝ) ^ 2))
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ = 1)
    (v : BoundedRepulsion) (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) :
    let s : S := some (c, false)
    let Z := Σ i : I, ExchangeOccupations S (Fintype.card (Fin (N i)))
    let F (n : ℕ) := ExchangeMixedArmFiber N s n
    let Dg (z : Z) := auxiliaryArmKineticDiagonal c false z.2.val (W z.1 z.2).val
    (∀ z, Summable (Dg z)) →
    Summable (fun z : Z ↦ p z.1 * ∑' a, Dg z a) →
    (∀ n (z : F n), ∀ᵐ x ∂exchangeSectorMeasure μ z.val.2.val, (W z.val.1 z.val.2).val x = 0 ∨
      ∀ a b : Fin n, a ≠ b → (fun i ↦ x s (Fin.cast z.property.symm i)) ∈
        localTorusGridPairSupport ⟨n, M⟩ base l cells a b →
        v.range < torusDistance M (x s (Fin.cast z.property.symm a)) (x s (Fin.cast z.property.symm b))) →
    ∃ out : FockSpectralTrial M (.bounded v),
      out.localGridMultipleCountMean base l cells = ∑' i, p i * occupationAuxiliaryGridExpectation (W i) c base l cells ∧
      out.localGridPairEnergyMean base l cells = 0 ∧ Summable out.weightedSectorEnergy ∧
      ∀ n (u : ConfigurationL2 ⟨n, M⟩), (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
        ∑' i, p i * ∑' d, exchangeFillingGradedArmProbe η s (auxiliaryPhysicalOccupationWave (N i) (W i)) n u d := by
  intro s Z F Dg hFinite hDiag hCore
  let w (n : ℕ) (z : F n) := p z.val.1
  let A (n : ℕ) := finiteMeasureL2HilbertBasis (volume : Measure (Configuration ⟨n, M⟩))
  let J (n : ℕ) (z : F n) := finiteMeasureL2BasisIndex (exchangeSectorSpectatorMeasure μ z.val.2.val s)
  let B (n : ℕ) (z : F n) : HilbertBasis (J n z) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ z.val.2.val s)) :=
    auxiliaryArmSpectatorBasis c false z.val.2.val
  have hColumns (n : ℕ) (z : F n) : ∃ D : J n z → hilbertFormDomain ⟨n, M⟩ (.bounded v),
      Summable (fun j ↦ ‖D j‖ ^ 2) ∧ ∀ j, (formEmbedding ⟨n, M⟩ (.bounded v) (D j)).val =
        localExchangeOutputColumn (auxiliaryArmWave c false z.val.2.val n z.property (W z.val.1 z.val.2).val) (B n z j) := by
    rcases z with ⟨z, rfl⟩
    exact exists_auxiliaryArmBoundedFormColumns c false z.2.val (W z.1 z.2) v (A (z.2.val s))
      (B (z.2.val s) ⟨z, rfl⟩) (hFinite z)
  choose D hDsum hD using hColumns
  let diag (z : Z) := ∑' a, Dg z a
  have hK (n : ℕ) (z : F n) :
      (∑' j, ∑ q : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (D n z j).val).2 q‖ ^ 2) = diag z.val := by
    have h := auxiliaryArmColumn_kineticSum c false z.val.2.val n z.property (W z.val.1 z.val.2).val (.bounded v)
      (A n) (B n z) (D n z) (hDsum n z) (hD n z)
    rcases z with ⟨z, rfl⟩
    exact h
  obtain ⟨hRows, hKin⟩ := auxiliaryMixedColumns_formRows_and_kinetic c false N p hp₀ hp W hW (.bounded v)
    A B D hD hDsum diag hK hDiag
  obtain ⟨hForm, hMass, hNumber⟩ := auxiliaryMixedColumns_mass_number c false N p hp₀ hp hN W hW (.bounded v)
    A B D hD hDsum hRows
  have hArm (n : ℕ) (z : F n) : scatteringTrialSectorMass (D n z) = ‖W z.val.1 z.val.2‖ ^ 2 :=
    auxiliaryArmColumn_mass c false z.val.2.val n z.property (W z.val.1 z.val.2).val (.bounded v)
      (A n) (B n z) (D n z) (hD n z)
  let g : ∀ n, (Σ z : F n, J n z) → hilbertFormDomain ⟨n, M⟩ (.bounded v) := exchangeFillingMixedArmColumn w D
  have hSquare : Monotone (fun n : ℕ ↦ (n : ℝ) ^ 2) := fun _ _ h ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 2
  have hN₂' : Summable (fun n ↦ scatteringTrialSectorMass (g n) * (n : ℝ) ^ 2) :=
    auxiliaryMixedColumns_numberMoment c false N p hp₀ hp W hW (.bounded v) D hArm hDsum hForm
      (fun n ↦ (n : ℝ) ^ 2) hSquare (fun _ ↦ sq_nonneg _) hN₂
  let out : FockSpectralTrial M (.bounded v) := exchangeFillingFockOfColumns g hForm hMass hNumber
  have hE : Summable out.weightedSectorEnergy :=
    exchangeFillingFockOfColumns_weightedSectorEnergy_summable_of_kinetic_numberSq v g hForm hMass hNumber hN₂' hKin
  obtain ⟨hCount, hPair, hProbe⟩ := auxiliaryMixedColumns_gridTrialWithProbe c N p hp₀ hN W hW v base l cells
    A B D hD hDsum hCore hForm hMass hNumber
  refine ⟨out, hCount, hPair, hE, fun n u ↦ (hProbe n u).trans ?_⟩
  exact tsum_auxiliaryArmRankOneProbe_eq_graded c false N p hp₀ hp.summable W (fun i ↦ (hW i).le) n u

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
