import BoseEinstein.ExchangeFillingManyChartAuxiliaryProbe

/-! A single genuine auxiliary marginal has all plateau and intrinsic probe readouts. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

local instance auxiliaryMixedProbeGridOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) :=
  Fintype.ofFinite _

set_option maxHeartbeats 2500000 in
/-- The true mixed comparison marginal reads the original plateau count,
zero comparison pair energy and each intrinsic rank-one test jointly. -/
theorem auxiliaryMixedColumns_gridTrialWithProbe
    (c : C) {I : Type} (N : I → ℕ) (p : I → ℝ) (hp₀ : ∀ i, 0 ≤ p i)
    (hN : Summable (fun i ↦ p i * (N i : ℝ)))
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
      (∀ n (z : F n), ∀ᵐ x ∂exchangeSectorMeasure μ z.val.2.val, (W z.val.1 z.val.2).val x = 0 ∨
        ∀ a b : Fin n, a ≠ b → (fun i ↦ x s (Fin.cast z.property.symm i)) ∈
          localTorusGridPairSupport ⟨n, M⟩ base l cells a b →
          v.range < torusDistance M (x s (Fin.cast z.property.symm a)) (x s (Fin.cast z.property.symm b))) →
      let g : ∀ n, (Σ z : F n, J n z) → hilbertFormDomain ⟨n, M⟩ (.bounded v) := exchangeFillingMixedArmColumn w D
      ∀ (hForm : ∀ n, Summable (fun j ↦ ‖g n j‖ ^ 2))
        (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (g n)) 1)
        (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (g n) * (n : ℝ))),
        let out := exchangeFillingFockOfColumns g hForm hMass hNumber
        out.localGridMultipleCountMean base l cells = ∑' i, p i * occupationAuxiliaryGridExpectation (W i) c base l cells ∧
        out.localGridPairEnergyMean base l cells = 0 ∧
        ∀ n u, (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
          ∑' z : F n, w n z * auxiliaryArmRankOneProbe c false z.val.2.val n z.property (W z.val.1 z.val.2).val u := by
  intro s F w K _ J _ A B D hD hDrows hCore g hForm hMass hNumber out
  refine ⟨?_, ?_, auxiliaryMixedColumns_rankOne c false N p hp₀ W (.bounded v) B D hD hForm hMass hNumber⟩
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
