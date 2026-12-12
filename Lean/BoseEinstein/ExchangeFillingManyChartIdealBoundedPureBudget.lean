import BoseEinstein.ExchangeFillingManyChartIdealBoundedPairBudget
import BoseEinstein.ExchangeFillingManyChartIdealHardSpherePureBudget

/-! Full bounded physical energy and ideal auxiliary kinetic energy of the upper exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private localExchangeOutputMarginal_rankOne_eq_norm from BoseEinstein.ExchangeFillingMarginalFormClosure

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))

local instance idealBoundedPureBudgetOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) :=
  Fintype.ofFinite _

/-- The physical arm charges the original bounded pair interaction.
The two auxiliary arms are charged their Fourier kinetic energy. -/
def manyChartPureBoundedArmEnergy (v : BoundedRepulsion) (N : ℕ)
    (W : ExchangeOccupationHilbertSum (I := Fin N) μ) (t : S) : ℝ :=
  rescaledKineticCoefficient *
    ((∑ k : ExchangeOccupations S (Fintype.card (Fin N)), ∑' i, manyChartPureFourierDiagonal N W k t i) +
      if t = none then manyChartBoundedOutputPair v N W else 0)

theorem manyChartPureFourierDiagonal_nonneg (N : ℕ)
    (W : ExchangeOccupationHilbertSum (I := Fin N) μ)
    (k : ExchangeOccupations S (Fintype.card (Fin N))) (t : S) (i : Occupation (k.val t)) :
    0 ≤ manyChartPureFourierDiagonal N W k t i := by
  unfold manyChartPureFourierDiagonal
  apply mul_nonneg (occupationKineticEnergy_nonneg _ _)
  rw [localExchangeOutputMarginal_rankOne_eq_norm
    (finiteMeasureL2HilbertBasis (volume : Measure (Configuration ⟨k.val t, side t⟩)))]
  exact sq_nonneg _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem manyChartPureBoundedArmEnergy_nonneg (v : BoundedRepulsion) (N : ℕ)
    (W : ExchangeOccupationHilbertSum (I := Fin N) μ) (t : S) :
    0 ≤ manyChartPureBoundedArmEnergy v N W t := by
  unfold manyChartPureBoundedArmEnergy
  apply mul_nonneg rescaledKineticCoefficient_pos.le
  apply add_nonneg
  · exact Finset.sum_nonneg (fun k _ ↦ tsum_nonneg (manyChartPureFourierDiagonal_nonneg N W k t))
  · split
    · unfold manyChartBoundedOutputPair
      apply Finset.sum_nonneg
      intro k _
      apply integral_nonneg
      intro x
      exact mul_nonneg ((Interaction.bounded v).pairEnergy_nonneg ⟨k.val none, L⟩ (x none))
        (sq_nonneg ‖(W k).val x‖)
    · exact le_rfl

variable [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Each genuine outgoing Gibbs wave has its full pure energy budget,
including the saved pair energy internal to the physical plateaus. -/
theorem manyChartIdealUpper_boundedPureEnergyBudget {b : Box}
    (F : ExchangeFillingNativeChartFamily C b.side M) {K r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hF : F.IsCanonicalUpper K)
    (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val) (hRange : 3 * r ≤ K / 4)
    (v : BoundedRepulsion) (hdr : v.range ≤ 2 * r)
    (s : SectorSpectralTrial b (.bounded v)) (w : BoundedRepulsion) (hb : 0 < b.particles)
    (P : C → Set (Torus b.side)) (hP : ∀ c, MeasurableSet (P c))
    (hPlateau : ∀ c x, x ∈ P c →
      localExchangeLift b.side (F.physicalOrigin c) x ∈ localExchangeInset (5 * K) (3 * K / 2))
    (j : ManyChartIdealInputLabel s C) :
    let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb j
    let f := (formEmbedding b (.bounded v) (s.state j.1)).val
    (∀ (k : ExchangeOccupations S (Fintype.card (Fin N))) t,
      Summable (manyChartPureFourierDiagonal N W k t)) ∧
    (∑ t, manyChartPureBoundedArmEnergy v N W t) +
      rescaledKineticCoefficient * manyChartBoundedPlateauPair v b P f ≤
      manyChartIdealInputRescaledEnergy s M j + manyChartIdealUpperPureCost F K r s w hb j := by
  intro N W f
  let Occ := ExchangeOccupations S (Fintype.card (Fin N))
  let q := manyChartIdealInputNumberBySpecies (b := b) j.2
  let U := manyChartIdealInputJet s M w j
  let e := manyChartIdealInputLabels hb j.2
  let E (k : Occ) (t : S) := ∑' i, manyChartPureFourierDiagonal N W k t i
  let pair := manyChartBoundedOutputPair v N W
  let saved := manyChartBoundedPlateauPair v b P f
  let inputPair := ∫ x, (Interaction.bounded v).pairEnergy b x * ‖f x‖ ^ 2
  let inputKin := ∑ t : Option C, ∑ p : Direction (inputSpeciesBox b.side M q t), ‖(U t).2 p‖ ^ 2
  let cost := ∑ p : Fin N × Fin 3, ∫ z, (F.kineticWeight (F.upperScreenAngle K r) p z).toReal *
    ‖(symmetricProductJetAt b.side M q e U).1 z‖ ^ 2 ∂Measure.pi (fun _ : Fin N ↦ inputVolume C b.side M)
  let A (k : Occ) (t : S) := manyChartPhysicalSpectatorBasis (L := b.side) (M := M) k.val t
  obtain ⟨E₀, hE₀, hKin⟩ := F.exists_manyChartIdealUpper_pureArmKinetic hK hr hF hrL hrM s w hb j A
  have hDiag (k : Occ) (t : S) : HasSum (manyChartPureFourierDiagonal N W k t) (E₀ k t) := hE₀ k t
  have hKin' : (∑ t, ∑ k : Occ, E k t) ≤ inputKin + cost := by
    change (∑ k : Occ, ∑ t, E₀ k t) ≤ inputKin + cost at hKin
    rw [Finset.sum_comm]
    simpa only [E, fun k t ↦ (hDiag k t).tsum_eq] using hKin
  have hPair : pair + saved ≤ inputPair :=
    F.manyChartIdealUpper_boundedPairBudget hK hr hF hRange v hdr s w hb P hP hPlateau j
  have hInput : rescaledKineticCoefficient * (inputKin + inputPair) = manyChartIdealInputRescaledEnergy s M j := by
    unfold inputKin
    rw [Fintype.sum_option, add_right_comm, mul_add]
    unfold manyChartIdealInputRescaledEnergy
    apply congrArg₂ (· + ·)
    · rfl
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (rescaledKineticCoefficient * ·) ((manyChartIdealInputForm_kinetic M w (j.2 c)).trans
        (occupationKineticEnergy_zeroModeEquiv M (j.2 c)).symm)
  refine ⟨fun k t ↦ (hDiag k t).summable, ?_⟩
  change (∑ t, rescaledKineticCoefficient * ((∑ k : Occ, E k t) + if t = none then pair else 0)) +
    rescaledKineticCoefficient * saved ≤ _
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ none), ← mul_add]
  have hLe : ((∑ t, ∑ k : Occ, E k t) + pair) + saved ≤ (inputKin + inputPair) + cost := by
    linarith only [hKin', hPair]
  refine (mul_le_mul_of_nonneg_left hLe rescaledKineticCoefficient_pos.le).trans_eq ?_
  rw [mul_add, hInput]
  rfl

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
