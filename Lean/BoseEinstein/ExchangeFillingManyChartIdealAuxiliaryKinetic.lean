import BoseEinstein.ExchangeFillingManyChartIdealPureArmKinetic
import BoseEinstein.ExchangeFillingManyChartAuxiliaryWeightedKinetic
import BoseEinstein.ExchangeFillingNativeManyChartUpperKineticBudget
import BoseEinstein.ExchangeFillingMarginalFormClosure

/-! The actual native auxiliary kinetic diagonals of the upper canonical-ideal Gibbs exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private manyChartCountablyGenerated_pi from BoseEinstein.ExchangeFillingManyChartAuxiliaryDiagonal
open private auxiliaryPhysicalOccupationWave_apply_of_total from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe
open private localExchangeOutputMarginal_rankOne_eq_norm from BoseEinstein.ExchangeFillingMarginalFormClosure

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))

local instance idealAuxiliaryKineticOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

instance manyChartPhysicalSpectators_countablyGenerated (k : S → ℕ) (s : S) :
    MeasurableSpace.CountablyGenerated (ExchangeSectorSpectators (X := fun t ↦ Torus (side t)) k s) := by
  let (j : {j : S // j ≠ s}) : MeasurableSpace.CountablyGenerated (Fin (k j.val) → Torus (side j.val)) :=
    manyChartCountablyGenerated_pi (fun _ ↦ Torus (side j.val))
  exact manyChartCountablyGenerated_pi (fun j : {j : S // j ≠ s} ↦ Fin (k j.val) → Torus (side j.val))

/-- A fixed countable spectator Hilbert basis in the actual physical output tori. -/
def manyChartPhysicalSpectatorBasis (k : S → ℕ) (s : S) :
    HilbertBasis (finiteMeasureL2BasisIndex (exchangeSectorSpectatorMeasure η k s)) ℂ
      (Lp ℂ 2 (exchangeSectorSpectatorMeasure η k s)) := finiteMeasureL2HilbertBasis _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1150000 in
/-- Exact identification of the native auxiliary kinetic coefficient with
any complete spectator basis in the common physical Fock coordinates. -/
theorem auxiliaryArmKineticDiagonal_eq_physical (c : C) (d : Bool) (k : S → ℕ) (W : ExchangeSectorL2 μ k)
    {J : Type} (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure η k (some (c, d)))))
    (a : Occupation (k (some (c, d)))) :
    auxiliaryArmKineticDiagonal c d k W a = occupationKineticEnergy M a *
      (localExchangeOutputMarginal B (exchangeSectorArmWave η k (some (c, d)) (physicalOutputSectorWave k W))
        (localExchangeRankOne ((occupationBasis ⟨k (some (c, d)), M⟩) a).val)).re := by
  let A := finiteMeasureL2HilbertBasis (volume : Measure (Configuration ⟨k (some (c, d)), M⟩))
  let u := ((occupationBasis ⟨k (some (c, d)), M⟩) a).val
  let f := auxiliaryArmWave c d k (k (some (c, d))) rfl W
  let g := exchangeSectorArmWave η k (some (c, d)) (physicalOutputSectorWave k W)
  have hf := localExchangeOutputMarginal_rankOne_eq_norm A (auxiliaryArmSpectatorBasis c d k) u f
  have hg := localExchangeOutputMarginal_rankOne_eq_norm A B u g
  have he := auxiliaryArmRankOneProbe_eq_physicalOutputSectorWave c d k W u
  exact congrArg (occupationKineticEnergy M a * ·) (hf.trans (he.trans hg.symm))

variable [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- All true outgoing live and discarded auxiliary Gibbs diagonals are finite.
The pure input kinetic plus a uniform quadratic number cost bounds the
actual kinetic of any selected arm over its full native occupation law. -/
theorem exists_manyChartIdealUpper_auxiliaryKinetic {b : Box} {v : Interaction} (F : ExchangeFillingNativeChartFamily C b.side M)
    {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (hF : F.IsCanonicalUpper K)
    (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ K / 16)
    (s : SectorSpectralTrial b v) (w : BoundedRepulsion) (hb : 0 < b.particles) :
    ∃ D > (0 : ℝ), ∀ (j : ManyChartIdealInputLabel s C) (c : C) (d : Bool),
      let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
      let q := manyChartIdealInputNumberBySpecies (b := b) j.2
      let U := manyChartIdealInputJet s M w j
      let W := manyChartIdealUpperOutput F K r s w hb j
      let Occ := ExchangeOccupations S (Fintype.card (Fin N))
      (∀ k : Occ, Summable (auxiliaryArmKineticDiagonal c d k.val (W k).val)) ∧
      (∑ k : Occ, ∑' a, auxiliaryArmKineticDiagonal c d k.val (W k).val a) ≤
        (∑ t : Option C, ∑ p : Direction (inputSpeciesBox b.side M q t), ‖(U t).2 p‖ ^ 2) + D * (N : ℝ) ^ 2 := by
  obtain ⟨D, hD, hBudget⟩ := F.exists_sum_integral_upperKineticWeight_le_countSquared hK hF hr hrL hrM hSmall
  refine ⟨D, hD, fun j c d ↦ ?_⟩
  dsimp only
  let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
  let Occ := ExchangeOccupations S (Fintype.card (Fin N))
  let W := manyChartIdealUpperOutput F K r s w hb j
  let ψ := auxiliaryPhysicalOccupationWave N W
  let s' : S := some (c, d)
  let A (k : Occ) (t : S) := manyChartPhysicalSpectatorBasis (L := b.side) (M := M) k.val t
  obtain ⟨E, hE, hTot⟩ := F.exists_manyChartIdealUpper_pureArmKinetic hK hr hF hrL hrM s w hb j A
  have hWave (k : Occ) : ψ k.val = physicalOutputSectorWave k.val (W k).val :=
    auxiliaryPhysicalOccupationWave_apply_of_total N W k
  have hDg (k : Occ) : HasSum (auxiliaryArmKineticDiagonal c d k.val (W k).val) (E k s') := by
    refine (hE k s').congr_fun ?_
    intro a
    exact (auxiliaryArmKineticDiagonal_eq_physical c d k.val (W k).val (A k s') a).trans
      (congrArg (fun X ↦ occupationKineticEnergy M a *
        (localExchangeOutputMarginal (A k s') (exchangeSectorArmWave _ k.val s' X)
          (localExchangeRankOne ((occupationBasis ⟨k.val s', M⟩) a).val)).re) (hWave k).symm)
  have hE₀ (k : Occ) (t : S) : 0 ≤ E k t := by
    rw [← (hE k t).tsum_eq]
    apply tsum_nonneg
    intro a
    apply mul_nonneg (occupationKineticEnergy_nonneg _ a)
    let u := ((occupationBasis ⟨k.val t, outputSpeciesSide b.side M t⟩) a).val
    let f := exchangeSectorArmWave _ k.val t (ψ k.val)
    have h := localExchangeOutputMarginal_rankOne_eq_norm (finiteMeasureL2HilbertBasis
      (volume : Measure (Configuration ⟨k.val t, outputSpeciesSide b.side M t⟩))) (A k t) u f
    exact (sq_nonneg (‖partialInnerProductL u f‖)).trans_eq h.symm
  refine ⟨fun k ↦ (hDg k).summable, ?_⟩
  calc
    _ = ∑ k : Occ, E k s' := Finset.sum_congr rfl (fun k _ ↦ (hDg k).tsum_eq)
    _ ≤ ∑ k : Occ, ∑ t : S, E k t := Finset.sum_le_sum (fun k _ ↦ Finset.single_le_sum (fun t _ ↦ hE₀ k t) (Finset.mem_univ s'))
    _ ≤ _ := hTot.trans (add_le_add le_rfl (hBudget _ (manyChartIdealInputLabels hb j.2) (manyChartIdealInputJet s M w j)
      (manyChartIdealInputJet_isBosonic s M w j) (norm_manyChartIdealInputJet_wave s M w j)))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
