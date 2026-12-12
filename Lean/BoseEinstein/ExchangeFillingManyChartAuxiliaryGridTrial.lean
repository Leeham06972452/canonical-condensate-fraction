import BoseEinstein.ExchangeFillingManyChartMixedArmMass
import BoseEinstein.ExchangeFillingManyChartComparisonColumns
import BoseEinstein.ExchangeFillingManyChartGridMixture

/-! The genuine auxiliary Fock arm realizes both the coarse count and comparison energy. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

local instance nativeAuxiliaryGridTrialOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) :=
  Fintype.ofFinite _

set_option maxHeartbeats 2300000 in
/-- The genuine live auxiliary Fock trial obtained from its normalized mixed
columns reads the original grid expectation and the zero local comparison energy. -/
theorem exists_auxiliaryMixedGridTrial
    (c : C) {I : Type} (N : I → ℕ) (p : I → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp : HasSum p 1) (hN : Summable (fun i ↦ p i * (N i : ℝ)))
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ = 1)
    (v : BoundedRepulsion) (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) :
    let s : S := some (c, false)
    let F (n : ℕ) := ExchangeMixedArmFiber N s n
    let w (n : ℕ) (z : F n) := p z.val.1
    ∀ {K : ℕ → Type} [∀ n, Countable (K n)] {J : ∀ n, F n → Type} [∀ n z, Countable (J n z)],
    ∀ (_A : ∀ n, HilbertBasis (K n) ℂ (ConfigurationL2 ⟨n, M⟩))
      (B : ∀ n (z : F n), HilbertBasis (J n z) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ z.val.2.val s)))
      (D : ∀ n z, J n z → hilbertFormDomain ⟨n, M⟩ (.bounded v)),
      (∀ n z j, (formEmbedding ⟨n, M⟩ (.bounded v) (D n z j)).val =
        localExchangeOutputColumn (auxiliaryArmWave c false z.val.2.val n z.property (W z.val.1 z.val.2).val) (B n z j)) →
      (∀ n z, Summable (fun j ↦ ‖D n z j‖ ^ 2)) →
      (∀ n, Summable (fun z ↦ w n z * ∑' j, ‖D n z j‖ ^ 2)) →
      (∀ n (z : F n), ∀ᵐ x ∂exchangeSectorMeasure μ z.val.2.val, (W z.val.1 z.val.2).val x = 0 ∨
        ∀ a b : Fin n, a ≠ b → (fun i ↦ x s (Fin.cast z.property.symm i)) ∈
          localTorusGridPairSupport ⟨n, M⟩ base l cells a b →
          v.range < torusDistance M (x s (Fin.cast z.property.symm a)) (x s (Fin.cast z.property.symm b))) →
      let g : ∀ n, (Σ z : F n, J n z) → hilbertFormDomain ⟨n, M⟩ (.bounded v) := exchangeFillingMixedArmColumn w D
      Summable (fun n ↦ ∑' j, quadraticEnergy ⟨n, M⟩ (.bounded v) (hilbertJetEquiv ⟨n, M⟩ (g n j).val)) →
      ∃ out : FockSpectralTrial M (.bounded v),
        out.localGridMultipleCountMean base l cells = ∑' i, p i * occupationAuxiliaryGridExpectation (W i) c base l cells ∧
        out.localGridPairEnergyMean base l cells = 0 ∧
        Summable out.weightedSectorEnergy ∧
          ∀ n, out.weightedSectorEnergy n = ∑' j, quadraticEnergy ⟨n, M⟩ (.bounded v) (hilbertJetEquiv ⟨n, M⟩ (g n j).val) := by
  intro s F w K _ J _ A B D hD hDrows hDsum hCore g hE
  obtain ⟨hForm, hMass, hNumber⟩ := auxiliaryMixedColumns_mass_number c false N p hp₀ hp hN W hW (.bounded v)
    A B D hD hDrows hDsum
  let out : FockSpectralTrial M (.bounded v) := exchangeFillingFockOfColumns g hForm hMass hNumber
  have hEnergy := exchangeFillingFockOfColumns_weightedSectorEnergy g hForm hMass hNumber
  refine ⟨out, ?_, ?_, hE.congr (fun n ↦ (hEnergy n).symm), hEnergy⟩
  · have hPos := exchangeFillingFockOfMixedColumns_localGridMultipleCountMean w (fun _ z ↦ hp₀ z.val.1)
      D hDrows hForm hMass hNumber base l cells
    have hRaw := auxiliaryMixedColumns_gridMultipleExpectation c false N p hp₀ hN W hW (.bounded v) base l cells A B D hD
    exact hPos.trans (hRaw.trans (tsum_congr fun i ↦ congrArg (p i * ·) (tsum_fintype _)))
  · apply auxiliaryMixedColumns_localGridPairEnergyMean_eq_zero v w D hForm hMass hNumber
    intro n z j
    rw [hD n z j]
    exact auxiliaryArmColumn_ae_support c false z.val.2.val n z.property (W z.val.1 z.val.2).val (B n z j)
      (fun x ↦ ∀ a b : Fin n, a ≠ b → x ∈ localTorusGridPairSupport ⟨n, M⟩ base l cells a b →
        v.range < torusDistance M (x a) (x b)) (hCore n z)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
