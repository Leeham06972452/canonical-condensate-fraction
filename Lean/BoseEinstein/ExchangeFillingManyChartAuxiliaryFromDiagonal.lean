import BoseEinstein.ExchangeFillingManyChartAuxiliaryGridTrial
import BoseEinstein.ExchangeFillingManyChartAuxiliaryEnergy

/-! The genuine mixed live auxiliary Fock trials from the actual weighted kinetic diagonal. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Filter Set
open scoped Classical ENNReal BigOperators

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

set_option maxHeartbeats 2500000 in
/-- The actual outgoing live auxiliary arm has its exact norm, grid count,
zero local comparison energy and summable full energy once its measured
kinetic diagonals and input number moments are finite. -/
theorem exists_auxiliaryMixedGridTrial_of_kineticDiagonals
    (c : C) {I : Type} (N : I → ℕ) (p : I → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (hN : Summable (fun i ↦ p i * (N i : ℝ))) (hN₂ : Summable (fun i ↦ p i * (N i : ℝ) ^ 2))
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ = 1)
    (v : BoundedRepulsion) (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) :
    let s : S := some (c, false)
    let Z := Σ i : I, ExchangeOccupations S (Fintype.card (Fin (N i)))
    let F (n : ℕ) := ExchangeMixedArmFiber N s n
    ∀ {K : ℕ → Type} [∀ n, Countable (K n)] {J : ∀ n, F n → Type} [∀ n z, Countable (J n z)],
    ∀ (_A : ∀ n, HilbertBasis (K n) ℂ (ConfigurationL2 ⟨n, M⟩))
      (B : ∀ n (z : F n), HilbertBasis (J n z) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ z.val.2.val s))),
      let Dg (n : ℕ) (z : F n) (a : Occupation n) := occupationKineticEnergy M a *
        (localExchangeOutputMarginal (B n z) (auxiliaryArmWave c false z.val.2.val n z.property (W z.val.1 z.val.2).val)
          (localExchangeRankOne ((occupationBasis ⟨n, M⟩) a).val)).re
      let diag (z : Z) : ℝ := ∑' a, Dg (z.2.val s) ⟨z, rfl⟩ a
      (∀ n z, Summable (Dg n z)) →
      Summable (fun z : Z ↦ p z.1 * diag z) →
      (∀ n (z : F n), ∀ᵐ x ∂exchangeSectorMeasure μ z.val.2.val, (W z.val.1 z.val.2).val x = 0 ∨
        ∀ a b : Fin n, a ≠ b → (fun i ↦ x s (Fin.cast z.property.symm i)) ∈
          localTorusGridPairSupport ⟨n, M⟩ base l cells a b →
          v.range < torusDistance M (x s (Fin.cast z.property.symm a)) (x s (Fin.cast z.property.symm b))) →
      ∃ out : FockSpectralTrial M (.bounded v),
        out.localGridMultipleCountMean base l cells = ∑' i, p i * occupationAuxiliaryGridExpectation (W i) c base l cells ∧
        out.localGridPairEnergyMean base l cells = 0 ∧ Summable out.weightedSectorEnergy := by
  intro s Z F K _ J _ A B Dg diag hFinite hDiag hCore
  let w (n : ℕ) (z : F n) := p z.val.1
  have hColumns (n : ℕ) (z : F n) : ∃ D : J n z → hilbertFormDomain ⟨n, M⟩ (.bounded v),
      Summable (fun j ↦ ‖D j‖ ^ 2) ∧ ∀ j, (formEmbedding ⟨n, M⟩ (.bounded v) (D j)).val =
        localExchangeOutputColumn (auxiliaryArmWave c false z.val.2.val n z.property (W z.val.1 z.val.2).val) (B n z j) := by
    rcases z with ⟨z, rfl⟩
    exact exists_auxiliaryArmBoundedFormColumns c false z.2.val (W z.1 z.2) v (A (z.2.val s))
      (B (z.2.val s) ⟨z, rfl⟩) (hFinite (z.2.val s) ⟨z, rfl⟩)
  choose D hDsum hD using hColumns
  have hK (n : ℕ) (z : F n) :
      (∑' j, ∑ q : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (D n z j).val).2 q‖ ^ 2) = diag z.val := by
    have h := auxiliaryArmColumn_kineticSum c false z.val.2.val n z.property (W z.val.1 z.val.2).val (.bounded v)
      (A n) (B n z) (D n z) (hDsum n z) (hD n z)
    rcases z with ⟨z, rfl⟩
    exact h
  obtain ⟨hFormRows, hKin⟩ := auxiliaryMixedColumns_formRows_and_kinetic c false N p hp₀ hp W hW (.bounded v)
    A B D hD hDsum diag hK hDiag
  obtain ⟨hForm, hMass, hNumber⟩ := auxiliaryMixedColumns_mass_number c false N p hp₀ hp hN W hW (.bounded v)
    A B D hD hDsum hFormRows
  have hArm (n : ℕ) (z : F n) : scatteringTrialSectorMass (D n z) = ‖W z.val.1 z.val.2‖ ^ 2 :=
    auxiliaryArmColumn_mass c false z.val.2.val n z.property (W z.val.1 z.val.2).val (.bounded v)
      (A n) (B n z) (D n z) (hD n z)
  let g : ∀ n, (Σ z : F n, J n z) → hilbertFormDomain ⟨n, M⟩ (.bounded v) := exchangeFillingMixedArmColumn w D
  have hSquare : Monotone (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
    fun _ _ h ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 2
  have hN₂' : Summable (fun n ↦ scatteringTrialSectorMass (g n) * (n : ℝ) ^ 2) :=
    auxiliaryMixedColumns_numberMoment c false N p hp₀ hp W hW (.bounded v) D hArm hDsum hForm
      (fun n ↦ (n : ℝ) ^ 2) hSquare (fun _ ↦ sq_nonneg _) hN₂
  let out : FockSpectralTrial M (.bounded v) := exchangeFillingFockOfColumns g hForm hMass hNumber
  have hE : Summable out.weightedSectorEnergy :=
    exchangeFillingFockOfColumns_weightedSectorEnergy_summable_of_kinetic_numberSq v g hForm hMass hNumber hN₂' hKin
  have hEnergy : Summable (fun n ↦ ∑' j, quadraticEnergy ⟨n, M⟩ (.bounded v) (hilbertJetEquiv ⟨n, M⟩ (g n j).val)) :=
    hE.congr (fun n ↦ exchangeFillingFockOfColumns_weightedSectorEnergy g hForm hMass hNumber n)
  obtain ⟨out, hCount, hPair, hE, _⟩ := exists_auxiliaryMixedGridTrial c N p hp₀ hp hN W hW v base l cells
    A B D hD hDsum hFormRows hCore hEnergy
  exact ⟨out, hCount, hPair, hE⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
