import BoseEinstein.ExchangeFillingManyChartLowerPurePair
import BoseEinstein.ExchangeFillingManyChartLowerBoundedInputEnergy

/-! The actual Gibbs-weighted bounded pair contraction for the lower exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (a : BoundedRepulsion)
local notation "v" => (fun _ : Option C ↦ Interaction.bounded a)
variable (input : ∀ s : Option C, FockSpectralTrial (inputSpeciesSide L M s) (.bounded a))
local notation "Ω" => GibbsProductIndex L M v input
local notation "S" => Option (C × Bool)
local notation "Occ" N => ExchangeOccupations S (Fintype.card (Fin N))

local instance lowerBoundedPairBudgetOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- The physical and live pair readouts of the original mixed occupation
blocks are summable and together bounded by the exact input pair mean. -/
theorem tsum_nativeGibbsLower_livePair_le_input {H K r : ℝ} (hK : 0 < K) (hr : 0 < r) (hF : F.IsCanonicalLower H K)
    (hd : a.range ≤ K / 2) (hdr : a.range ≤ 2 * r) (hInput : ∀ s, Summable (input s).weightedSectorEnergy) :
    let N := nativeGibbsTotalCount L M v input
    let W := F.nativeGibbsLowerOccupationsAtLabel v input H K r
    let p (x : Ω) := ∏ s, (input s).fullSpectralWeight (x s)
    let J := Σ x : Ω, Occ (N x)
    let pair (t : S) (z : J) := p z.1 * lowerBoundedOccupationPair a z.2.val (W z.1 z.2).val t
    (∀ t : Option C, Summable (pair (t.map fun c ↦ (c,false)))) ∧
      ((∑' z : J, pair none z) + ∑ c : C, ∑' z : J, pair (some (c,false)) z) ≤ ∑ s, (input s).pairEnergyMean := by
  intro N W p J pair
  let G (t : S) (x : Ω) := ∑ k : Occ (N x), lowerBoundedOccupationPair a k.val (W x k).val t
  let I (x : Ω) := ∑ s, nativeGibbsIncidentPairEnergy v input s (x s)
  have hI : HasSum (fun x : Ω ↦ p x * I x) (∑ s, (input s).pairEnergyMean) :=
    hasSum_nativeGibbsIncidentPairEnergy v input hInput
  have hp (x : Ω) : 0 ≤ p x := Finset.prod_nonneg (fun s _ ↦ (input s).fullSpectralWeight_nonneg _)
  have hG₀ (t : S) (x : Ω) : 0 ≤ G t x := Finset.sum_nonneg (fun k _ ↦ lowerBoundedOccupationPair_nonneg a k.val _ t)
  have hPure (x : Ω) : (∑ t : Option C, G (t.map fun c ↦ (c,false)) x) ≤ I x := by
    let y := nativeGibbsTotalIndexEquiv L M v input x
    have h := F.nativeGibbsLower_pureLivePair_le a input hK hr hF hd hdr y.1 y.2
    rw [Fintype.sum_option]
    have hReorder : G none x + (∑ c : C, G (some (c,false)) x) =
        ∑ k : Occ (N x), (lowerBoundedOccupationPair a k.val (W x k).val none +
          ∑ c : C, lowerBoundedOccupationPair a k.val (W x k).val (some (c,false))) := by
      dsimp only [G]
      rw [← Finset.sum_comm, Finset.sum_add_distrib]
    change G none x + (∑ c : C, G (some (c,false)) x) ≤ I x
    rw [hReorder]
    exact h
  have hRow (t : Option C) : Summable (fun x ↦ p x * G (t.map fun c ↦ (c,false)) x) := by
    refine hI.summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hp x) (hG₀ _ x)) (fun x ↦ ?_)
    exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun t _ ↦ hG₀ (t.map fun c ↦ (c,false)) x)
      (Finset.mem_univ t)).trans (hPure x)) (hp x)
  have hSigma (t : Option C) : Summable (pair (t.map fun c ↦ (c,false))) := by
    have hPair₀ (z : J) : 0 ≤ pair (t.map fun c ↦ (c,false)) z :=
      mul_nonneg (hp z.1) (lowerBoundedOccupationPair_nonneg a z.2.val _ _)
    refine (summable_sigma_of_nonneg hPair₀).mpr ⟨
      fun x ↦ (hasSum_fintype (fun k : Occ (N x) ↦ pair (t.map fun c ↦ (c,false)) ⟨x,k⟩)).summable,
      (hRow t).congr (fun x ↦ ?_)⟩
    change p x * G (t.map fun c ↦ (c,false)) x = ∑' k : Occ (N x),
      p x * lowerBoundedOccupationPair a k.val (W x k).val (t.map fun c ↦ (c,false))
    rw [tsum_mul_left, tsum_fintype]
  have hEq (t : Option C) : (∑' z : J, pair (t.map fun c ↦ (c,false)) z) = ∑' x, p x * G (t.map fun c ↦ (c,false)) x := by
    refine (hSigma t).tsum_sigma.trans (tsum_congr (fun x ↦ ?_))
    change (∑' k : Occ (N x), p x * lowerBoundedOccupationPair a k.val (W x k).val (t.map fun c ↦ (c,false))) = _
    rw [tsum_mul_left, tsum_fintype]
  refine ⟨hSigma, ?_⟩
  calc
    _ = ∑ t : Option C, ∑' z : J, pair (t.map fun c ↦ (c,false)) z := by rw [Fintype.sum_option]; rfl
    _ = ∑' x, ∑ t : Option C, p x * G (t.map fun c ↦ (c,false)) x := by
      simp_rw [hEq]
      exact (Summable.tsum_finsetSum (fun t _ ↦ hRow t)).symm
    _ ≤ ∑' x, p x * I x := by
      refine (summable_sum (s := Finset.univ) (fun t _ ↦ hRow t)).tsum_le_tsum (fun x ↦ ?_) hI.summable
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hPure x) (hp x)
    _ = _ := hI.tsum_eq

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
