import BoseEinstein.ExchangeFillingManyChartIdealBoundedPureBudget
import BoseEinstein.ExchangeFillingManyChartBoundedPhysicalFock
import BoseEinstein.ExchangeFillingManyChartPhysicalSectorSupport

/-! Exact bounded physical Fock marginal of the upper canonical and ideal exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal InnerProductSpace

open private auxiliaryPhysicalOccupationWave_apply_of_total auxiliaryPhysicalOccupationWave_apply_of_other
  from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe
open private localExchangeOutputMarginal_rankOne_eq_norm from BoseEinstein.ExchangeFillingMarginalFormClosure
open private hasSum_prod_of_nonneg_rows from BoseEinstein.FockHusimiSpectralCost
open private manyChartPhysicalBoundedKineticDiagonal_nonneg from BoseEinstein.ExchangeFillingManyChartBoundedPhysicalFock

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "s₀" => (none : S)
local notation "counts" => exchangeFillingGradedArmCounts s₀
local notation "Rest" => ({t : S // t ≠ s₀} → ℕ)

local instance boundedMarginalOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) :=
  Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem integral_physicalOutputSectorWave_pair_eq (v : BoundedRepulsion) (k : S → ℕ)
    (W : ExchangeSectorL2 μ k) :
    (∫ x, (Interaction.bounded v).pairEnergy ⟨k none, L⟩ (x none) *
      ‖physicalOutputSectorWave k W x‖ ^ 2 ∂exchangeSectorMeasure η k) =
      ∫ x, (Interaction.bounded v).pairEnergy ⟨k none, L⟩ (x none) * ‖W x‖ ^ 2 ∂exchangeSectorMeasure μ k := by
  let e := physicalOutputSectorEquiv (L := L) (M := M) k
  let h := (measurePreserving_physicalOutputSectorEquiv (L := L) (M := M) k).symm e
  let f (x : ExchangeSectorPositions (outputTorus L M) k) :=
    (Interaction.bounded v).pairEnergy ⟨k none, L⟩ (x none) * ‖W x‖ ^ 2
  calc
    _ = ∫ x, f (e.symm x) ∂exchangeSectorMeasure η k := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving W h] with x hx
      change physicalOutputSectorWave k W x = W (e.symm x) at hx
      rw [hx]
      rfl
    _ = _ := h.integral_comp e.symm.measurableEmbedding f

set_option backward.isDefEq.respectTransparency false in
private theorem manyChartPhysicalBoundedKineticDiagonal_zero (ψ : ExchangeFillingOccupationAmbient η)
    (k : S → ℕ) (hk : ψ k = 0) : manyChartPhysicalBoundedKineticDiagonal ψ k = 0 := by
  funext i
  let f := exchangeSectorArmWave η k s₀ (ψ k)
  let x := ((occupationBasis ⟨k none, L⟩) i).val
  have h := localExchangeOutputMarginal_rankOne_eq_norm
    (finiteMeasureL2HilbertBasis (volume : Measure (Configuration ⟨k none, L⟩)))
    (manyChartPhysicalSpectatorBasis (L := L) (M := M) k s₀) x f
  have hZ : ‖partialInnerProductL x f‖ ^ 2 = 0 := by
    simp only [f, hk, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  exact (congrArg (occupationKineticEnergy L i * ·) (h.trans hZ)).trans (mul_zero _)

private theorem manyChartPhysicalBoundedOccupationEnergy_zero (v : BoundedRepulsion)
    (ψ : ExchangeFillingOccupationAmbient η) (k : S → ℕ) (hk : ψ k = 0) :
    manyChartPhysicalBoundedOccupationEnergy v ψ k = 0 := by
  simp only [manyChartPhysicalBoundedOccupationEnergy, manyChartPhysicalBoundedKineticDiagonal_zero ψ k hk,
    Pi.zero_apply, tsum_zero, zero_add, hk]
  calc
    _ = ∫ _x : ExchangeSectorPositions (fun t ↦ Torus (side t)) k, (0 : ℝ) ∂exchangeSectorMeasure η k := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero ℂ 2 (exchangeSectorMeasure η k)] with x hx
      change ((0 : ExchangeSectorL2 η k) x) = 0 at hx
      change (Interaction.bounded v).pairEnergy ⟨k none, L⟩ (x none) * ‖(0 : ExchangeSectorL2 η k) x‖ ^ 2 = 0
      rw [hx, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    _ = _ := by simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
private theorem hasSum_manyChartBoundedOccupationEnergy_of_total (v : BoundedRepulsion)
    (N : ℕ) (W : ExchangeOccupationHilbertSum (I := Fin N) μ) :
    let ψ := auxiliaryPhysicalOccupationWave N W
    HasSum (manyChartPhysicalBoundedOccupationEnergy v ψ)
      ((∑ k : ExchangeOccupations S (Fintype.card (Fin N)), ∑' i, manyChartPureFourierDiagonal N W k s₀ i) +
        manyChartBoundedOutputPair v N W) := by
  intro ψ
  let Occ := ExchangeOccupations S (Fintype.card (Fin N))
  let E := manyChartPhysicalBoundedOccupationEnergy v ψ
  let U : Set (S → ℕ) := {k | (∑ t, k t) = Fintype.card (Fin N)}
  have hFit : U.indicator E = E := by
    funext k
    by_cases hk : k ∈ U
    · exact indicator_of_mem hk _
    · rw [indicator_of_notMem hk]
      exact (manyChartPhysicalBoundedOccupationEnergy_zero v ψ k
        (auxiliaryPhysicalOccupationWave_apply_of_other N W k
          (by simpa only [U, Set.mem_ofPred_eq, Fintype.card_fin] using hk))).symm
  have hOcc (k : Occ) : E k.val =
      (∑' i, manyChartPureFourierDiagonal N W k s₀ i) +
      ∫ x, (Interaction.bounded v).pairEnergy ⟨k.val none, L⟩ (x none) *
        ‖(W k).val x‖ ^ 2 ∂exchangeSectorMeasure μ k.val := by
    unfold E manyChartPhysicalBoundedOccupationEnergy
    apply congrArg₂ (· + ·) rfl
    rw [auxiliaryPhysicalOccupationWave_apply_of_total N W k]
    exact integral_physicalOutputSectorWave_pair_eq v k.val (W k).val
  have hS : Summable E := by
    rw [← hFit]
    exact (summable_subtype_iff_indicator (s := U) (f := E)).mp (hasSum_fintype (fun k : Occ ↦ E k.val)).summable
  have hT : (∑' k, E k) =
      (∑ k : Occ, ∑' i, manyChartPureFourierDiagonal N W k s₀ i) + manyChartBoundedOutputPair v N W := by
    calc
      _ = ∑' k : U, E k.val := ((tsum_subtype U E).trans (congrArg tsum hFit)).symm
      _ = _ := by
        change (∑' k : Occ, E k.val) = _
        rw [tsum_fintype]
        simp only [hOcc, Finset.sum_add_distrib, manyChartBoundedOutputPair]
        rfl
  exact hT ▸ hS.hasSum

variable [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The physical bounded Gibbs output, with its exact number, probe,
and full energy traces, is reconstructed from the measured canonical and
ideal exchange alone. -/
theorem exists_manyChartIdealUpper_boundedPhysicalFock {b : Box}
    (F : ExchangeFillingNativeChartFamily C b.side M) {K r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hF : F.IsCanonicalUpper K) (hrL : 6 * r < b.side.val)
    (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ K / 16)
    (v : BoundedRepulsion) (hdr : v.range ≤ 2 * r)
    (s : SectorSpectralTrial b (.bounded v)) (w : BoundedRepulsion) (hb : 0 < b.particles)
    (P : C → Set (Torus b.side)) (hP : ∀ c, MeasurableSet (P c))
    (hPlateau : ∀ c x, x ∈ P c →
      localExchangeLift b.side (F.physicalOrigin c) x ∈ localExchangeInset (5 * K) (3 * K / 2))
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let J := ManyChartIdealInputLabel s C
    let τ := fun t : S ↦ (volume : Measure (Torus (outputSpeciesSide b.side M t)))
    let N (j : J) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb
    let q := manyChartIdealInputWeight (C := C) s M β u
    let ψ (j : J) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let E (t : S) (j : J) := manyChartPureBoundedArmEnergy v (N j) (W j) t
    let cost := manyChartIdealUpperPureCost F K r s w hb
    ∃ out : FockSpectralTrial b.side (.bounded v),
      Summable out.weightedSectorEnergy ∧
      rescaledKineticCoefficient * (∑' n, out.weightedSectorEnergy n) = ∑' j, q j * E none j ∧
      Summable (fun j ↦ q j * cost j) ∧
      (∀ n, out.numberWeight n = ∑' z : J × Rest, q z.1 * ‖ψ z.1 (counts n z.2)‖ ^ 2) ∧
      ∀ n (g : ConfigurationL2 ⟨n, b.side⟩),
        (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
          ∑' j, q j * ∑' d, exchangeFillingGradedArmProbe τ s₀ (ψ j) n g d := by
  intro J τ N W q ψ E cost
  have hQ := manyChartIdealInputWeight_hasSum (C := C) s M hβ hu
  have hQ₀ := manyChartIdealInputWeight_nonneg (C := C) s M β u
  have hWave (j : J) : ‖ψ j‖ = 1 :=
    (norm_auxiliaryPhysicalOccupationWave (N j) (W j)).trans (norm_manyChartIdealUpperOutput F K r s w hb j)
  have hTotal (j : J) (k : S → ℕ) (h : (∑ t, k t) ≠ N j) : ψ j k = 0 :=
    auxiliaryPhysicalOccupationWave_apply_of_other (N j) (W j) k h
  have hN : Summable (fun j ↦ q j * (N j : ℝ)) :=
    (summable_manyChartIdealInput_totalNumber (C := C) s M hβ hu).congr (fun j ↦ by
      rw [show N j = _ from manyChartIdealInputLastLabel_add_one hb j.2])
  have hN₂ : Summable (fun j ↦ q j * (N j : ℝ) ^ 2) :=
    (summable_manyChartIdealInput_totalNumber_sq (C := C) s M hβ hu).congr (fun j ↦ by
      rw [show N j = _ from manyChartIdealInputLastLabel_add_one hb j.2])
  have hSym (j : J) (k : S → ℕ) : ψ j k ∈ exchangeBosonicSector τ k := by
    by_cases hk : (∑ t, k t) = N j
    · let k' : ExchangeOccupations S (Fintype.card (Fin (N j))) := ⟨k, hk.trans (Fintype.card_fin _).symm⟩
      rw [show ψ j k = physicalOutputSectorWave k (W j k').val from
        auxiliaryPhysicalOccupationWave_apply_of_total (N j) (W j) k']
      exact physicalOutputSectorWave_mem_bosonic k (W j k')
    · rw [hTotal j k hk]
      exact Submodule.zero_mem _
  have hRange : 3 * r ≤ K / 4 := hSmall.trans (by linarith)
  have hPure (j : J) := F.manyChartIdealUpper_boundedPureEnergyBudget hK hr hF hrL hrM hRange v hdr s w hb
    P hP hPlateau j
  have hKin (j : J) (k : S → ℕ) : Summable (manyChartPhysicalBoundedKineticDiagonal (ψ j) k) := by
    by_cases hk : (∑ t, k t) = N j
    · let k' : ExchangeOccupations S (Fintype.card (Fin (N j))) := ⟨k, hk.trans (Fintype.card_fin _).symm⟩
      exact (hPure j).1 k' s₀
    · rw [manyChartPhysicalBoundedKineticDiagonal_zero (ψ j) k (hTotal j k hk)]
      exact summable_zero
  obtain ⟨D, _, hB⟩ := F.exists_sum_integral_upperKineticWeight_le_countSquared hK hF hr hrL hrM hSmall
  have hCost₀ (j : J) : 0 ≤ cost j := mul_nonneg rescaledKineticCoefficient_pos.le
    (Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))))
  have hCostBound (j : J) : cost j ≤ rescaledKineticCoefficient * D * (N j : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (hB _ (manyChartIdealInputLabels hb j.2) (manyChartIdealInputJet s M w j)
      (manyChartIdealInputJet_isBosonic s M w j) (norm_manyChartIdealInputJet_wave s M w j))
      rescaledKineticCoefficient_pos.le).trans_eq (mul_assoc _ _ _).symm
  have hCost : Summable (fun j ↦ q j * cost j) :=
    (hN₂.mul_left (rescaledKineticCoefficient * D)).of_nonneg_of_le
      (fun j ↦ mul_nonneg (hQ₀ j) (hCost₀ j))
      (fun j ↦ (mul_le_mul_of_nonneg_left (hCostBound j) (hQ₀ j)).trans_eq (by ring))
  let saved (j : J) := rescaledKineticCoefficient * manyChartBoundedPlateauPair v b P
    (formEmbedding b (.bounded v) (s.state j.1)).val
  have hSaved (j : J) : 0 ≤ saved j := mul_nonneg rescaledKineticCoefficient_pos.le
    (manyChartBoundedPlateauPair_nonneg v b P _)
  have hQe := (manyChartIdealInput_weightedEnergyBudget s M hβ hu E saved cost
    (fun t j ↦ manyChartPureBoundedArmEnergy_nonneg v (N j) (W j) t) hSaved hCost (fun j ↦ (hPure j).2)).1
  let e (j : J) (k : S → ℕ) := manyChartPhysicalBoundedOccupationEnergy v (ψ j) k
  have he₀ (j : J) (k : S → ℕ) : 0 ≤ e j k := add_nonneg (tsum_nonneg (fun i ↦
    manyChartPhysicalBoundedKineticDiagonal_nonneg (ψ j) k i))
    (integral_nonneg (fun x ↦ mul_nonneg ((Interaction.bounded v).pairEnergy_nonneg ⟨k none, b.side⟩ (x none))
      (sq_nonneg ‖ψ j k x‖)))
  have hRow (j : J) : HasSum (e j) (rescaledKineticCoefficient⁻¹ * E none j) := by
    have h := hasSum_manyChartBoundedOccupationEnergy_of_total v (N j) (W j)
    change HasSum (e j) _ at h
    convert h using 1
    unfold E manyChartPureBoundedArmEnergy
    rw [ite_eq_left rfl, ← mul_assoc, inv_mul_cancel₀ rescaledKineticCoefficient_pos.ne', one_mul]
  have hQe' : Summable (fun j ↦ q j * (rescaledKineticCoefficient⁻¹ * E none j)) :=
    ((hQe none).mul_left rescaledKineticCoefficient⁻¹).congr (fun j ↦ mul_left_comm _ _ _)
  have hEnergy := hasSum_prod_of_nonneg_rows (fun z : J × (S → ℕ) ↦ mul_nonneg (hQ₀ z.1) (he₀ z.1 z.2))
      (fun j ↦ (hRow j).mul_left (q j)) hQe'.hasSum
  obtain ⟨out, hNumber, hOut, hProbe⟩ := exists_manyChartPhysicalBoundedFock v ψ q hQ₀ hQ hWave N hTotal
    hN hSym hKin hEnergy.summable
  refine ⟨out, hOut.summable, ?_, hCost, hNumber, hProbe⟩
  rw [hOut.tsum_eq, hEnergy.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [mul_left_comm rescaledKineticCoefficient (q j), ← mul_assoc rescaledKineticCoefficient,
    mul_inv_cancel₀ rescaledKineticCoefficient_pos.ne', one_mul]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
