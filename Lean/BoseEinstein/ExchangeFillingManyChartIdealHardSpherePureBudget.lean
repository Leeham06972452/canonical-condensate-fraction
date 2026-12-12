import BoseEinstein.ExchangeFillingManyChartPhysicalKineticReadout
import BoseEinstein.ExchangeFillingManyChartIdealHardSphereArmKinetic
import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryKinetic
import BoseEinstein.ExchangeFillingManyChartIdealWeightedEnergy

/-! Pure exact upper energy budget with the hard-sphere physical and ideal auxiliary diagonals. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private localExchangeOutputMarginal_rankOne_eq_norm from BoseEinstein.ExchangeFillingMarginalFormClosure

noncomputable section

variable {C : Type} [Fintype C] {L M a : SideLength}

local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))
local notation "μ" => outputSpeciesVolume L M (C := C)

local instance idealHardSpherePureBudgetOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

/-- The true unrescaled physical hard-sphere energy coefficient of one
native occupation block, in the common Gibbs output coordinates. -/
def manyChartPureHardSphereDiagonal (N : ℕ) (W : ExchangeOccupationHilbertSum (I := Fin N) μ)
    (k : ExchangeOccupations S (Fintype.card (Fin N))) (i : HardSphereEigenIndex ⟨k.val none, L⟩ a) : ℝ :=
  let f := exchangeSectorArmWave η k.val (none : S) (auxiliaryPhysicalOccupationWave N W k.val)
  hardSphereEigenenergy ⟨k.val none, L⟩ a i * (localExchangeOutputMarginal (manyChartPhysicalSpectatorBasis k.val (none : S)) f
    (localExchangeRankOne (hardSphereEigenvector ⟨k.val none, L⟩ a i).val)).re

/-- The true unrescaled periodic Fourier kinetic diagonal of one native occupation block. -/
def manyChartPureFourierDiagonal (N : ℕ) (W : ExchangeOccupationHilbertSum (I := Fin N) μ)
    (k : ExchangeOccupations S (Fintype.card (Fin N))) (t : S) (i : Occupation (k.val t)) : ℝ :=
  let f := exchangeSectorArmWave η k.val t (auxiliaryPhysicalOccupationWave N W k.val)
  occupationKineticEnergy (side t) i * (localExchangeOutputMarginal (manyChartPhysicalSpectatorBasis k.val t) f
    (localExchangeRankOne ((occupationBasis ⟨k.val t, side t⟩) i).val)).re

/-- Physical hard-sphere energy and ideal live/discarded kinetic in the exact pure output. -/
def manyChartPureHardSphereArmEnergy (N : ℕ) (W : ExchangeOccupationHilbertSum (I := Fin N) μ) : S → ℝ
  | none => rescaledKineticCoefficient * ∑ k : ExchangeOccupations S (Fintype.card (Fin N)),
      ∑' i, manyChartPureHardSphereDiagonal (a := a) N W k i
  | some (c, d) => rescaledKineticCoefficient * ∑ k : ExchangeOccupations S (Fintype.card (Fin N)),
      ∑' i, manyChartPureFourierDiagonal N W k (some (c, d)) i

variable [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]

/-- The actual positive screen and angular kinetic cost of the pure canonical-ideal input. -/
def manyChartIdealUpperPureCost {b : Box} {v : Interaction} (F : ExchangeFillingNativeChartFamily C b.side M)
    (K r : ℝ) (s : SectorSpectralTrial b v) (w : BoundedRepulsion) (hb : 0 < b.particles) (j : ManyChartIdealInputLabel s C) : ℝ :=
  let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
  let q := manyChartIdealInputNumberBySpecies (b := b) j.2
  let e := manyChartIdealInputLabels hb j.2
  let U := manyChartIdealInputJet s M w j
  rescaledKineticCoefficient * ∑ p : Fin N × Fin 3, ∫ z, (F.kineticWeight (F.upperScreenAngle K r) p z).toReal *
    ‖(symmetricProductJetAt b.side M q e U).1 z‖ ^ 2 ∂Measure.pi (fun _ : Fin N ↦ inputVolume C b.side M)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- True physical and auxiliary pure energy charges satisfy the canonical
input energy inequality with the actual measured native cost. Their exact
original spectral diagonals are summable in every occupation block. -/
theorem manyChartIdealUpper_hardSpherePureEnergyBudget {b : Box} (F : ExchangeFillingNativeChartFamily C b.side M)
    {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (hF : F.IsCanonicalUpper K)
    (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val) (hRange : 3 * r ≤ K / 4) (ha : a.val < 2 * r)
    (s : SectorSpectralTrial b (.hardSphere a)) (w : BoundedRepulsion) (hb : 0 < b.particles)
    (j : ManyChartIdealInputLabel s C) :
    let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb j
    let Occ := ExchangeOccupations S (Fintype.card (Fin N))
    let E := manyChartPureHardSphereArmEnergy (a := a) N W
    (∀ k : Occ, Summable (manyChartPureHardSphereDiagonal (a := a) N W k)) ∧
    (∀ (k : Occ) (c : C) (d : Bool), Summable (manyChartPureFourierDiagonal N W k (some (c, d)))) ∧
    (∀ t, 0 ≤ E t) ∧
      (∑ t, E t) ≤ manyChartIdealInputRescaledEnergy s M j + manyChartIdealUpperPureCost F K r s w hb j := by
  intro N W Occ E
  let A (k : Occ) (t : S) := manyChartPhysicalSpectatorBasis (L := b.side) (M := M) k.val t
  obtain ⟨U, hPhysical, hAuxiliary, hJoint⟩ := F.exists_manyChartIdealUpper_hardSphereArmKinetic hK hr hF hrL hrM hRange ha s w hb j A
  have hAux (k : Occ) (c : C) (d : Bool) := hAuxiliary k (some (c, d)) (Option.some_ne_none (c, d))
  have hPhys (k : Occ) : HasSum (manyChartPureHardSphereDiagonal (a := a) N W k) (U k none) := hPhysical k
  have hFour (k : Occ) (c : C) (d : Bool) : HasSum (manyChartPureFourierDiagonal N W k (some (c, d))) (U k (some (c, d))) := hAux k c d
  have hE₀ (k : Occ) (t : S) : 0 ≤ U k t := by
    rcases t with _ | ⟨c, d⟩
    · exact (hPhys k).nonneg (physicalOccupationArmEnergyDiagonal_nonneg a (auxiliaryPhysicalOccupationWave N W) k.val)
    · apply (hFour k c d).nonneg
      intro i
      let t : S := some (c, d)
      let x := ((occupationBasis ⟨k.val t, M⟩) i).val
      let f := exchangeSectorArmWave (fun t : S ↦ (volume : Measure (Torus (outputSpeciesSide b.side M t)))) k.val t (auxiliaryPhysicalOccupationWave N W k.val)
      have h := localExchangeOutputMarginal_rankOne_eq_norm (finiteMeasureL2HilbertBasis
        (volume : Measure (Configuration ⟨k.val t, M⟩))) (A k t) x f
      exact mul_nonneg (occupationKineticEnergy_nonneg _ _) ((sq_nonneg ‖partialInnerProductL x f‖).trans_eq h.symm)
  have hE (t : S) : E t = rescaledKineticCoefficient * ∑ k : Occ, U k t := by
    cases t with
    | none => exact congrArg (rescaledKineticCoefficient * ·) (Finset.sum_congr rfl (fun k _ ↦ (hPhys k).tsum_eq))
    | some t => exact congrArg (rescaledKineticCoefficient * ·) (Finset.sum_congr rfl (fun k _ ↦ (hFour k t.1 t.2).tsum_eq))
  refine ⟨fun k ↦ (hPhys k).summable, fun k c d ↦ (hFour k c d).summable,
    fun t ↦ (mul_nonneg rescaledKineticCoefficient_pos.le (Finset.sum_nonneg (fun k _ ↦ hE₀ k t))).trans_eq (hE t).symm, ?_⟩
  simp_rw [hE]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left hJoint rescaledKineticCoefficient_pos.le).trans_eq ?_
  let q := manyChartIdealInputNumberBySpecies (b := b) j.2
  let h (t : Option C) := ∑ p : Direction (inputSpeciesBox b.side M q t), ‖(manyChartIdealInputJet s M w j t).2 p‖ ^ 2
  have hField : rescaledKineticCoefficient * (∑ t : Option C, h t) = manyChartIdealInputRescaledEnergy s M j := by
    rw [Fintype.sum_option, mul_add]
    unfold manyChartIdealInputRescaledEnergy
    apply congrArg₂ (· + ·)
    · apply congrArg (rescaledKineticCoefficient * ·)
      simp [h, manyChartIdealInputJet, quadraticEnergy, Interaction.pairEnergy]
      rfl
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (rescaledKineticCoefficient * ·) ((manyChartIdealInputForm_kinetic M w (j.2 c)).trans
        (occupationKineticEnergy_zeroModeEquiv M (j.2 c)).symm)
  rw [mul_add, hField]
  rfl

end
end ExchangeFillingNativeChartFamily
end BoseEinstein





