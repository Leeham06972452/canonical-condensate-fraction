import BoseEinstein.ExchangeFillingManyChartAuxiliaryDiagonal
import BoseEinstein.ExchangeFillingManyChartMixedPosition
import BoseEinstein.ExchangeFillingManyChartAuxiliaryProbe
import BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe

/-! Exact positive position observables and entropy probes of one actual auxiliary trial. -/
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
/-- The exact native auxiliary marginal simultaneously reads positive position
tests with integrable number growth and all intrinsic physical Fock probes. -/
theorem exists_auxiliaryMixedPositionTrial_with_physicalProbes
    (c : C) (d : Bool) {I : Type} (N : I → ℕ) (p : I → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (hN : Summable (fun i ↦ p i * (N i : ℝ))) (hN₂ : Summable (fun i ↦ p i * (N i : ℝ) ^ 2))
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ = 1)
    (v : BoundedRepulsion) :
    let s : S := some (c, d)
    let Z := Σ i : I, ExchangeOccupations S (Fintype.card (Fin (N i)))
    let Dg (z : Z) := auxiliaryArmKineticDiagonal c d z.2.val (W z.1 z.2).val
    (∀ z, Summable (Dg z)) →
    Summable (fun z : Z ↦ p z.1 * ∑' a, Dg z a) →
    ∃ out : FockSpectralTrial M (.bounded v),
      Summable out.weightedSectorEnergy ∧
      (∀ (G : ∀ n, Configuration ⟨n, M⟩ → ℝ), (∀ n, Measurable (G n)) →
        (∀ n x, 0 ≤ G n x) → ∀ (Glim : ℕ → ℝ), (∀ n, 0 ≤ Glim n) →
        Monotone Glim → (∀ n x, G n x ≤ Glim n) →
        (∀ n (σ : Equiv.Perm (Fin n)) x, G n (relabelConfiguration ⟨n, M⟩ σ x) = G n x) →
        Summable (fun i ↦ p i * Glim (N i)) →
        (∑' n, out.weightedSectorObservable (fun m t ↦ t.positionMean (G m)) n) =
          ∑' i, p i * ∑' k, auxiliaryOccupationPositionTest (W i) c d G k) ∧
      ∀ n (u : ConfigurationL2 ⟨n, M⟩), (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
        ∑' i, p i * ∑' e, exchangeFillingGradedArmProbe η s (auxiliaryPhysicalOccupationWave (N i) (W i)) n u e := by
  intro s Z Dg hFinite hDiag
  let F (n : ℕ) := ExchangeMixedArmFiber N s n
  let w (n : ℕ) (z : F n) := p z.val.1
  let A (n : ℕ) := finiteMeasureL2HilbertBasis (volume : Measure (Configuration ⟨n, M⟩))
  let J (n : ℕ) (z : F n) := finiteMeasureL2BasisIndex (exchangeSectorSpectatorMeasure μ z.val.2.val s)
  let B (n : ℕ) (z : F n) : HilbertBasis (J n z) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ z.val.2.val s)) :=
    auxiliaryArmSpectatorBasis c d z.val.2.val
  have hColumns (n : ℕ) (z : F n) : ∃ D : J n z → hilbertFormDomain ⟨n, M⟩ (.bounded v),
      Summable (fun j ↦ ‖D j‖ ^ 2) ∧ ∀ j, (formEmbedding ⟨n, M⟩ (.bounded v) (D j)).val =
        localExchangeOutputColumn (auxiliaryArmWave c d z.val.2.val n z.property (W z.val.1 z.val.2).val) (B n z j) := by
    rcases z with ⟨z, rfl⟩
    exact exists_auxiliaryArmBoundedFormColumns c d z.2.val (W z.1 z.2) v (A (z.2.val s))
      (B (z.2.val s) ⟨z, rfl⟩) (hFinite z)
  choose D hDsum hD using hColumns
  let diag (z : Z) := ∑' a, Dg z a
  have hK (n : ℕ) (z : F n) :
      (∑' j, ∑ q : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (D n z j).val).2 q‖ ^ 2) = diag z.val := by
    have h := auxiliaryArmColumn_kineticSum c d z.val.2.val n z.property (W z.val.1 z.val.2).val (.bounded v)
      (A n) (B n z) (D n z) (hDsum n z) (hD n z)
    rcases z with ⟨z, rfl⟩
    exact h
  obtain ⟨hRows, hKin⟩ := auxiliaryMixedColumns_formRows_and_kinetic c d N p hp₀ hp W hW (.bounded v)
    A B D hD hDsum diag hK hDiag
  obtain ⟨hForm, hMass, hNumber⟩ := auxiliaryMixedColumns_mass_number c d N p hp₀ hp hN W hW (.bounded v)
    A B D hD hDsum hRows
  have hArm (n : ℕ) (z : F n) : scatteringTrialSectorMass (D n z) = ‖W z.val.1 z.val.2‖ ^ 2 :=
    auxiliaryArmColumn_mass c d z.val.2.val n z.property (W z.val.1 z.val.2).val (.bounded v)
      (A n) (B n z) (D n z) (hD n z)
  let g : ∀ n, (Σ z : F n, J n z) → hilbertFormDomain ⟨n, M⟩ (.bounded v) := exchangeFillingMixedArmColumn w D
  have hSquare : Monotone (fun n : ℕ ↦ (n : ℝ) ^ 2) := fun _ _ h ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 2
  have hN₂' : Summable (fun n ↦ scatteringTrialSectorMass (g n) * (n : ℝ) ^ 2) :=
    auxiliaryMixedColumns_numberMoment c d N p hp₀ hp W hW (.bounded v) D hArm hDsum hForm
      (fun n ↦ (n : ℝ) ^ 2) hSquare (fun _ ↦ sq_nonneg _) hN₂
  let out : FockSpectralTrial M (.bounded v) := exchangeFillingFockOfColumns g hForm hMass hNumber
  have hE : Summable out.weightedSectorEnergy :=
    exchangeFillingFockOfColumns_weightedSectorEnergy_summable_of_kinetic_numberSq v g hForm hMass hNumber hN₂' hKin
  refine ⟨out, hE, ?_, ?_⟩
  · intro G hG hG₀ Glim hLim₀ hLim hBound hSym hMoment
    exact auxiliaryMixedColumns_weightedPositionExpectation c d N p hp₀ W hW (.bounded v)
      G hG hG₀ Glim hLim₀ hLim hBound hSym hMoment A B D hD hDsum hForm hMass hNumber
  · intro n u
    exact (auxiliaryMixedColumns_rankOne c d N p hp₀ W (.bounded v) B D hD hForm hMass hNumber n u).trans
      (tsum_auxiliaryArmRankOneProbe_eq_graded c d N p hp₀ hp.summable W (fun i ↦ (hW i).le) n u)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
