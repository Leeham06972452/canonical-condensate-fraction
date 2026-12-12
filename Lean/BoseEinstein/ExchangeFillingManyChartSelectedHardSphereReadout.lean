import BoseEinstein.ExchangeFillingManyChartSelectedHardSphereFock
import BoseEinstein.FockHusimiSpectralCost

/-! Exact reindexing of the selected hard-sphere kinetic trace. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private auxiliaryPhysicalOccupationWave_apply_of_other from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe
open private exchangeFillingNumberLawEquiv from BoseEinstein.ExchangeFillingManyChartNativeNumberLaw
open private localExchangeOutputMarginal_rankOne_eq_norm from BoseEinstein.ExchangeFillingMarginalFormClosure
open private hasSum_prod_of_nonneg_rows from BoseEinstein.FockHusimiSpectralCost

variable {C : Type} [Fintype C] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (outputSpeciesSide L M t)))
local notation "μ" => outputSpeciesVolume L M (C := C)
variable (s₀ : Option (C × Bool))
local notation "Rest" => ({t : S // t ≠ s₀} → ℕ)
local notation "counts" => exchangeFillingGradedArmCounts s₀
local notation "B[" n "]" => Box.mk n (outputSpeciesSide L M s₀)

local instance manyChartSelectedHardSphereKineticReadoutFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

/-- The actual selected hard-sphere kinetic diagonal in one occupation block. -/
def hardSphereOccupationArmEnergyDiagonal (a : SideLength) (ψ : ExchangeFillingOccupationAmbient η) (k : S → ℕ)
    (i : HardSphereEigenIndex B[k s₀] a) : ℝ :=
  hardSphereEigenenergy B[k s₀] a i * (localExchangeOutputMarginal (manyChartPhysicalSpectatorBasis k s₀)
    (exchangeSectorArmWave η k s₀ (ψ k)) (localExchangeRankOne (hardSphereEigenvector B[k s₀] a i).val)).re

set_option backward.isDefEq.respectTransparency false in
theorem hardSphereOccupationArmEnergyDiagonal_nonneg (a : SideLength)
    (ψ : ExchangeFillingOccupationAmbient η) (k : S → ℕ) (i : HardSphereEigenIndex B[k s₀] a) :
    0 ≤ hardSphereOccupationArmEnergyDiagonal s₀ a ψ k i := by
  unfold hardSphereOccupationArmEnergyDiagonal
  apply mul_nonneg (hardSphereEigenenergy_nonneg _ _ _)
  have h := localExchangeOutputMarginal_rankOne_eq_norm (finiteMeasureL2HilbertBasis (volume : Measure (Configuration B[k s₀])))
    (manyChartPhysicalSpectatorBasis (L := L) (M := M) k s₀) (hardSphereEigenvector B[k s₀] a i).val
    (exchangeSectorArmWave η k s₀ (ψ k))
  exact (sq_nonneg _).trans_eq h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem hardSphereOccupationArmEnergyDiagonal_zero (a : SideLength)
    (ψ : ExchangeFillingOccupationAmbient η) (k : S → ℕ) (hk : ψ k = 0) :
    hardSphereOccupationArmEnergyDiagonal s₀ a ψ k = 0 := by
  funext i
  have h := localExchangeOutputMarginal_rankOne_eq_norm (finiteMeasureL2HilbertBasis (volume : Measure (Configuration B[k s₀])))
    (manyChartPhysicalSpectatorBasis (L := L) (M := M) k s₀) (hardSphereEigenvector B[k s₀] a i).val
    (exchangeSectorArmWave η k s₀ (ψ k))
  have hZ := congrArg (fun x ↦ ‖partialInnerProductL (hardSphereEigenvector B[k s₀] a i).val (exchangeSectorArmWave η k s₀ x)‖ ^ 2) hk
  simp only [map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hZ
  exact (congrArg (hardSphereEigenenergy B[k s₀] a i * ·) (h.trans hZ)).trans (mul_zero _)

private theorem hardSphereGradedArmEnergyDiagonal_transfer (a : SideLength) (ψ : ExchangeFillingOccupationAmbient η)
    (k : S → ℕ) (n : ℕ) (hn : k s₀ = n) :
    let B := manyChartPhysicalSpectatorBasis (L := L) (M := M) k s₀
    let g := exchangeFillingSelectedArmWave (outputSpeciesSide L M) s₀ ψ k n hn
    let D (i : HardSphereEigenIndex B[n] a) := hardSphereEigenenergy B[n] a i *
      (localExchangeOutputMarginal B g (localExchangeRankOne (hardSphereEigenvector B[n] a i).val)).re
    (Summable (hardSphereOccupationArmEnergyDiagonal s₀ a ψ k) → Summable D) ∧
    (∑' i, D i) = ∑' i, hardSphereOccupationArmEnergyDiagonal s₀ a ψ k i := by
  subst n
  exact ⟨id, rfl⟩

set_option maxHeartbeats 1450000 in
/-- A pure fixed-total occupation wave has exactly its finite hard-sphere
energy sum over all graded selected positions. -/
theorem hasSum_selectedHardSphereOccupationArmEnergy (a : SideLength) (N : ℕ)
    (W : ExchangeOccupationHilbertSum (I := Fin N) μ)
    (E : ExchangeOccupations S (Fintype.card (Fin N)) → ℝ) :
    let ψ := auxiliaryPhysicalOccupationWave N W
    (∀ k, HasSum (hardSphereOccupationArmEnergyDiagonal s₀ a ψ k.val) (E k)) →
    (∀ k, Summable (hardSphereOccupationArmEnergyDiagonal s₀ a ψ k)) ∧
    HasSum (fun k : S → ℕ ↦ ∑' i, hardSphereOccupationArmEnergyDiagonal s₀ a ψ k i) (∑ k, E k) := by
  intro ψ hE
  let Occ := ExchangeOccupations S (Fintype.card (Fin N))
  let D (k : S → ℕ) := hardSphereOccupationArmEnergyDiagonal s₀ a ψ k
  let U : Set (S → ℕ) := {k | (∑ s, k s) = Fintype.card (Fin N)}
  have hZero (k : S → ℕ) (hk : k ∉ U) : D k = 0 := hardSphereOccupationArmEnergyDiagonal_zero s₀ a ψ k
    (auxiliaryPhysicalOccupationWave_apply_of_other N W k (by simpa only [U, Set.mem_ofPred_eq, Fintype.card_fin] using hk))
  refine ⟨fun k ↦ ?_, ?_⟩
  · by_cases h : k ∈ U
    · exact (hE ⟨k, h⟩).summable
    · change Summable (D k)
      rw [hZero k h]
      exact summable_zero
  · let A (k : S → ℕ) := ∑' i, D k i
    have hFit : U.indicator A = A := by
      funext k
      by_cases hk : k ∈ U
      · exact indicator_of_mem hk _
      · rw [indicator_of_notMem hk, show A k = 0 by simp only [A, hZero k hk, Pi.zero_apply, tsum_zero]]
    have hTS : (∑' k : Occ, A k.val) = ∑ k : Occ, E k := by
      rw [tsum_fintype]
      exact Finset.sum_congr rfl (fun k _ ↦ (hE k).tsum_eq)
    have hA : Summable A := by
      have hOcc : Summable (fun k : U ↦ A k.val) := (hasSum_fintype (fun k : Occ ↦ A k.val)).summable
      have h := (summable_subtype_iff_indicator (s := U) (f := A)).mp hOcc
      rwa [hFit] at h
    exact ((tsum_subtype U A).trans (congrArg tsum hFit)).symm.trans hTS ▸ hA.hasSum

set_option maxHeartbeats 1850000 in
/-- The same finite pure occupation diagonals sum to the full graded selected
trace after weighting by the actual incident Gibbs ensemble. -/
theorem hasSum_selectedHardSphereGradedArmEnergy_weighted {J : Type} (a : SideLength)
    (N : J → ℕ) (W : ∀ j, ExchangeOccupationHilbertSum (I := Fin (N j)) μ) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (E : ∀ j, ExchangeOccupations S (Fintype.card (Fin (N j))) → ℝ) :
    let ψ (j : J) := auxiliaryPhysicalOccupationWave (N j) (W j)
    (∀ j k, HasSum (hardSphereOccupationArmEnergyDiagonal s₀ a (ψ j) k.val) (E j k)) →
    Summable (fun j ↦ p j * ∑ k, E j k) →
    (∀ n j (d : Rest), Summable (hardSphereGradedArmEnergyDiagonal s₀ a (ψ j) n d)) ∧
    HasSum (fun z : ℕ × J × Rest ↦ p z.2.1 * ∑' i, hardSphereGradedArmEnergyDiagonal s₀ a (ψ z.2.1) z.1 z.2.2 i)
      (∑' j, p j * ∑ k, E j k) := by
  intro ψ hE hW
  have hP (j : J) := hasSum_selectedHardSphereOccupationArmEnergy s₀ a (N j) (W j) (E j) (hE j)
  refine ⟨fun n j d ↦ ?_, ?_⟩
  · exact (hardSphereGradedArmEnergyDiagonal_transfer s₀ a (ψ j) (counts n d) n
      (exchangeFillingGradedArmCounts_self s₀ n d)).1 ((hP j).1 (counts n d))
  · let f (z : J × (S → ℕ)) := p z.1 * ∑' i, hardSphereOccupationArmEnergyDiagonal s₀ a (ψ z.1) z.2 i
    have hf₀ (z : J × (S → ℕ)) : 0 ≤ f z := mul_nonneg (hp z.1)
      (tsum_nonneg (hardSphereOccupationArmEnergyDiagonal_nonneg s₀ a (ψ z.1) z.2))
    have hRow (j : J) : HasSum (fun k ↦ f (j, k)) (p j * ∑ k, E j k) := ((hP j).2.mul_left (p j))
    have hf := hasSum_prod_of_nonneg_rows hf₀ hRow hW.hasSum
    have h := (exchangeFillingNumberLawEquiv (J := J) s₀).hasSum_iff.mpr hf
    refine h.congr_fun (fun z ↦ congrArg (p z.2.1 * ·) ?_)
    exact (hardSphereGradedArmEnergyDiagonal_transfer s₀ a (ψ z.2.1) (counts z.1 z.2.2) z.1
      (exchangeFillingGradedArmCounts_self s₀ z.1 z.2.2)).2

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

