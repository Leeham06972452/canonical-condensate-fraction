import BoseEinstein.ExchangeFillingManyChartLowerInputPair
import BoseEinstein.ExchangeFillingManyChartLowerPureArmKinetic
import BoseEinstein.ExchangeFillingManyChartUpperInputFixedNumber

/-! The genuine lower output contracts the physical and retained bounded pair energies. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private GibbsProductIndex nativeGibbsSectorJet_bosonic from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private boundedTorusPairWeight from BoseEinstein.ExchangeFillingNativeManyChartInteractions
open private occupationSpeciesPair from BoseEinstein.ExchangeFillingNativeManyChartOccupationPairs

variable {C : Type} [Fintype C] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))
local notation "Occ" n => ExchangeOccupations S (Fintype.card (Fin n))
local notation "wL" v => boundedTorusPairWeight v L
local notation "wM" v => boundedTorusPairWeight v M

local instance lowerPurePairOccupationsFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

omit [Fintype C] in
/-- The exact physical pair expectation of a selected arm of one native block. -/
def lowerBoundedOccupationPair (a : BoundedRepulsion) (k : S → ℕ) (W : ExchangeSectorL2 μ k) (t : S) : ℝ :=
  ∫ x, (Interaction.bounded a).pairEnergy ⟨k t, side t⟩ (x t) *
    ‖physicalOutputSectorWave k W x‖ ^ 2 ∂exchangeSectorMeasure η k

theorem lowerBoundedOccupationPair_nonneg (a : BoundedRepulsion) (k : S → ℕ) (W : ExchangeSectorL2 μ k) (t : S) :
    0 ≤ lowerBoundedOccupationPair a k W t :=
  integral_nonneg (fun _ ↦ mul_nonneg (Interaction.pairEnergy_nonneg _ _ _) (sq_nonneg _))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem orderedLivePairEnergy_eq_physical (a : BoundedRepulsion) {m : ℕ} (k : Occ (m + 1))
    (x : ExchangeSectorPositions (fun t ↦ Torus (side t)) k.val) :
    occupationOrderedLivePairEnergy (wL a) (wM a) k ((physicalOutputSectorEquiv k.val).symm x) =
      2 * ((Interaction.bounded a).pairEnergy ⟨k.val none, L⟩ (x none) +
        ∑ c : C, (Interaction.bounded a).pairEnergy ⟨k.val (some (c, false)), M⟩ (x (some (c, false)))) := by
  let y := (physicalOutputSectorEquiv k.val).symm x
  have hZero {q : ℕ} {Y : Type} (x : Fin q → Y) : exchangeFillingOrderedPairs (fun _ _ ↦ (0 : ℝ)) x = 0 := by
    simp [exchangeFillingOrderedPairs]
  have hNone : exchangeFillingOrderedPairs (occupationSpeciesPair (wL a) (wM a) none) (y none) =
      2 * (Interaction.bounded a).pairEnergy ⟨k.val none, L⟩ (x none) := by
    exact (show exchangeFillingOrderedPairs (occupationSpeciesPair (wL a) (wM a) none) (y none) =
        exchangeFillingOrderedPairs (fun z w ↦ a.periodize L (z - w)) (x none) by
      change exchangeFillingOrderedPairs (fun z w ↦ (ENNReal.ofReal (a.periodize L (z - w))).toReal) (x none) = _
      simp only [ENNReal.toReal_ofReal (a.periodize_nonneg _ _)]).trans
      (exchangeFillingOrderedPairs_periodize_eq_twice ⟨k.val none, L⟩ a (x none))
  have hSome (c : C) : (∑ d : Bool, exchangeFillingOrderedPairs
      (occupationSpeciesPair (wL a) (wM a) (some (c,d))) (y (some (c,d)))) =
      2 * (Interaction.bounded a).pairEnergy ⟨k.val (some (c,false)), M⟩ (x (some (c,false))) := by
    rw [Fintype.sum_bool]
    have hDead := hZero (y (some (c,true)))
    have hLive : exchangeFillingOrderedPairs (occupationSpeciesPair (wL a) (wM a) (some (c,false)))
        (y (some (c,false))) = exchangeFillingOrderedPairs (fun z w ↦ a.periodize M (z - w)) (x (some (c,false))) := by
      change exchangeFillingOrderedPairs (fun z w ↦ (ENNReal.ofReal (a.periodize M (z - w))).toReal) (x (some (c,false))) = _
      simp only [ENNReal.toReal_ofReal (a.periodize_nonneg _ _)]
    change exchangeFillingOrderedPairs (fun _ _ ↦ 0) (y (some (c,true))) + _ = _
    exact (congrArg₂ (· + ·) hDead hLive).trans ((zero_add _).trans
      (exchangeFillingOrderedPairs_periodize_eq_twice ⟨k.val (some (c,false)), M⟩ a (x (some (c,false)))))
  change occupationOrderedLivePairEnergy (wL a) (wM a) k y = _
  rw [occupationOrderedLivePairEnergy, Fintype.sum_option, Fintype.sum_prod_type, hNone, mul_add, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun c _ ↦ hSome c))

set_option backward.isDefEq.respectTransparency false in
private theorem integral_orderedLivePairEnergy_eq_physical (a : BoundedRepulsion) {m : ℕ} (k : Occ (m + 1))
    (W : ExchangeSectorL2 μ k.val) :
    (∫ x, occupationOrderedLivePairEnergy (wL a) (wM a) k x * ‖W x‖ ^ 2 ∂exchangeSectorMeasure μ k.val) =
      2 * (lowerBoundedOccupationPair a k.val W none + ∑ c : C, lowerBoundedOccupationPair a k.val W (some (c,false))) := by
  let e := physicalOutputSectorEquiv (L := L) (M := M) k.val
  let he := (measurePreserving_physicalOutputSectorEquiv (L := L) (M := M) k.val).symm e
  let V := physicalOutputSectorWave k.val W
  let P (t : S) (x : ExchangeSectorPositions (fun t ↦ Torus (side t)) k.val) :=
    (Interaction.bounded a).pairEnergy ⟨k.val t, side t⟩ (x t)
  have hInt (t : S) : Integrable (fun x ↦ P t x * ‖V x‖ ^ 2) (exchangeSectorMeasure η k.val) := by
    let b : Box := ⟨k.val t, side t⟩
    obtain ⟨D, _, hD⟩ := (Interaction.bounded a).pairEnergy_bounded b
    have ht : Measurable (fun x : ExchangeSectorPositions (fun t ↦ Torus (side t)) k.val ↦ x t) := measurable_pi_apply t
    exact integrable_weighted_norm_sq (P t) (((Interaction.bounded a).measurable_pairEnergy b).comp ht)
      (fun _ ↦ Interaction.pairEnergy_nonneg _ _ _) (fun x ↦ hD (x t)) V
  rw [← he.integral_comp e.symm.measurableEmbedding]
  trans ∫ x, 2 * ((P none x * ‖V x‖ ^ 2) + ∑ c : C, P (some (c,false)) x * ‖V x‖ ^ 2) ∂exchangeSectorMeasure η k.val
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving W he] with x hx
    change V x = W (e.symm x) at hx
    rw [orderedLivePairEnergy_eq_physical a k x, ← hx, ← Finset.sum_mul]
    change 2 * (P none x + ∑ c : C, P (some (c,false)) x) * ‖V x‖ ^ 2 = _
    ring
  · rw [integral_const_mul, integral_add (hInt none) (integrable_finsetSum _ (fun c _ ↦ hInt (some (c,false)))),
      integral_finsetSum _ (fun c _ ↦ hInt (some (c,false)))]
    rfl

variable [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (F : ExchangeFillingNativeChartFamily C L M) (a : BoundedRepulsion)
local notation "v" => (fun _ : Option C ↦ Interaction.bounded a)
variable (input : ∀ s : Option C, FockSpectralTrial (inputSpeciesSide L M s) (.bounded a))
local notation "Src[" N "]" => NativeGibbsTotalIndex L M v input N

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
def nativeGibbsInputPairAtSector (N : ℕ) (x : Src[N]) (t : Option C) : ℝ :=
  let b := inputSpeciesBox L M x.1.val t
  ∫ z, (Interaction.bounded a).pairEnergy b z * ‖(nativeGibbsSectorJet L M v input x.1.val x.2 t).1 z‖ ^ 2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2750000 in
/-- Each actual original lower Gibbs eigenlabel has a nonincreasing sum
of the bounded pair energies on its physical and live auxiliary outputs. -/
theorem nativeGibbsLower_pureLivePair_le {H K r : ℝ} (hK : 0 < K) (hr : 0 < r) (hF : F.IsCanonicalLower H K)
    (hd : a.range ≤ K / 2) (hdr : a.range ≤ 2 * r) (N : ℕ) (x : Src[N]) :
    let W := F.nativeGibbsLowerOccupationsAtSector v input H K r N x
    (∑ k : Occ N, (lowerBoundedOccupationPair a k.val (W k).val none +
      ∑ c : C, lowerBoundedOccupationPair a k.val (W k).val (some (c,false)))) ≤
      ∑ t : Option C, nativeGibbsInputPairAtSector a input N x t := by
  cases N with
  | zero =>
      intro W
      have hZero (k : Occ 0) (t : S) : lowerBoundedOccupationPair a k.val (W k).val t = 0 := by
        have hk : k.val t = 0 := Nat.eq_zero_of_le_zero (by
          simpa only [k.property, Fintype.card_fin] using
            Finset.single_le_sum (f := k.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t))
        have h : IsEmpty (Fin (k.val t)) := by rw [hk]; infer_instance
        simp [lowerBoundedOccupationPair, Interaction.pairEnergy, Finset.sum_of_isEmpty]
      simp only [hZero, Finset.sum_const_zero, add_zero]
      exact Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ mul_nonneg (Interaction.pairEnergy_nonneg _ _ _) (sq_nonneg _)))
  | succ m =>
      intro W
      let q := x.1.val
      let e := nativeGibbsLabelEquiv (m + 1) x.1
      let V := nativeGibbsSectorJet L M v input q x.2
      let U := symmetricProductInputRepresentative L M q e V
      let u := (symmetricProductJetAt L M q e V).1
      have hNorm (s : Option C) : ‖(V s).1‖ = 1 := ((input s).sector (q s) (x.2 s).1).orthonormal_state.norm_eq_one (x.2 s).2
      have h := F.integral_lowerOccupations_orderedInteraction_le hK hr hF a hd hdr u U
        (measurable_symmetricProductInputRepresentative L M q e V)
        (symmetricProductInputRepresentative_ae L M q e V)
        (symmetricProductInputRepresentative_symmetric L M q e V) (q none)
        (symmetricProductInputRepresentative_fixedPhysicalNumber q e V)
      change (∑ k : Occ (m + 1), ∫ x', occupationOrderedLivePairEnergy (wL a) (wM a) k x' * ‖(W k).val x'‖ ^ 2
        ∂exchangeSectorMeasure μ k.val) ≤ _ at h
      rw [integral_symmetricProductInput_orderedSameSpeciesPairs q e V
        (nativeGibbsSectorJet_bosonic L M v input q x.2) hNorm a] at h
      simp_rw [integral_orderedLivePairEnergy_eq_physical] at h
      apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
      simpa only [Finset.mul_sum, nativeGibbsInputPairAtSector, V, q] using h

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
