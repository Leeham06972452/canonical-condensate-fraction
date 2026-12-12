import BoseEinstein.ExchangeFillingNativePairOccupation
import BoseEinstein.PositionWeightedMass

/-! Hard-core exclusion passes into every actual occupation sector. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength}

local instance nativeHardCoreOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations (Option Bool) n) :=
  Fintype.ofFinite _

local notation "Species" => exchangeFillingOutputTorus L M
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "Point" => ExchangeFillingChartPoint L M M
local notation "OutputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))
local notation "Occ" => ExchangeOccupations (Option Bool) (Fintype.card ι)

set_option maxHeartbeats 1700000 in
/-- If a nonnegative pair cost has zero weight on the actual labelled wave,
the actual reblocked wave in every occupation block excludes the same pairs. -/
theorem exchangeFillingNative_reblock_ae_noArmPair
    (s : Option Bool) (w : Species s → Species s → ℝ) (hw : Measurable (Function.uncurry w))
    {D : ℝ} (hD : 0 ≤ D) (h₀ : ∀ x y, 0 ≤ w x y) (h₁ : ∀ x y, w x y ≤ D)
    (V : Lp ℂ 2 OutputVolume) (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂OutputVolume, V (x ∘ σ) = V x)
    (hPair : ∀ᵐ x ∂OutputVolume, ∀ i j, i ≠ j →
      exchangeFillingNativeArmPairWeight s w (x i) (x j) ≠ 0 → V x = 0) :
    let W := exchangeFillingNativeTagging L M V
    let hW := exchangeFillingNativeTagging_preserves_symmetry L M V hSym
    let A := exchangeFillingAssignmentIsometry SpeciesVolume W
    let hA := exchangeFillingAssignmentIsometry_mem_bosonic SpeciesVolume W hW
    let R := exchangeBosonicReblock SpeciesVolume ⟨A, hA⟩
    ∀ k : Occ, ∀ᵐ x ∂exchangeSectorMeasure SpeciesVolume k.val,
      (R k).val x = 0 ∨ ∀ i j : Fin (k.val s), i ≠ j → w (x s i) (x s j) = 0 := by
  intro W hW A hA R
  let G (k : Occ) := exchangeFillingOccupationArmOrderedPairs s w k
  have hZero : (∫ x, exchangeFillingNativeArmOrderedPairs s w x * ‖V x‖ ^ 2 ∂OutputVolume) = 0 := by
    trans (∫ _ : ι → Point, (0 : ℝ) ∂OutputVolume)
    swap
    · exact integral_zero _ _
    apply integral_congr_ae
    filter_upwards [hPair] with x hx
    by_cases hV : V x = 0
    · simp [hV]
    have hW0 : exchangeFillingNativeArmOrderedPairs s w x = 0 := by
      unfold exchangeFillingNativeArmOrderedPairs
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      by_cases hEq : i = j
      · rw [ite_eq_left hEq]
      · rw [ite_eq_right hEq]
        by_contra hNZ
        exact hV (hx i j hEq hNZ)
    rw [hW0, zero_mul]
  have hTrace := integral_exchangeFillingNativeArmOrderedPairs_eq_reblock s w hw hD h₀ h₁ V hSym
  have hG₀ (k : Occ) (x : ExchangeSectorPositions Species k.val) : 0 ≤ G k x :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split <;> first | exact le_rfl | exact h₀ _ _
  have hGD (k : Occ) (x : ExchangeSectorPositions Species k.val) : G k x ≤ ∑ _ : Fin (k.val s), ∑ _ : Fin (k.val s), D :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by split <;> first | exact hD | exact h₁ _ _
  have hG (k : Occ) : Measurable (G k) := by
    apply Finset.measurable_sum _
    intro i _
    apply Finset.measurable_sum _
    intro j _
    by_cases h : i = j
    · simp [h]
    · simp only [h, ite_false]
      have hi : Measurable (fun x : ExchangeSectorPositions Species k.val ↦ x s i) :=
        (measurable_pi_apply i).comp (measurable_pi_apply s)
      have hj : Measurable (fun x : ExchangeSectorPositions Species k.val ↦ x s j) :=
        (measurable_pi_apply j).comp (measurable_pi_apply s)
      exact hw.comp (hi.prodMk hj)
  have hSum : (∑ k : Occ, ∫ x, G k x * ‖(R k).val x‖ ^ 2 ∂exchangeSectorMeasure SpeciesVolume k.val) = 0 :=
    hTrace.trans hZero
  intro k
  have hPos (l : Occ) (x : ExchangeSectorPositions Species l.val) : 0 ≤ G l x * ‖(R l).val x‖ ^ 2 :=
    mul_nonneg (hG₀ l x) (sq_nonneg _)
  have hK : (∫ x, G k x * ‖(R k).val x‖ ^ 2 ∂exchangeSectorMeasure SpeciesVolume k.val) = 0 := by
    refine le_antisymm ?_ (integral_nonneg (hPos k))
    rw [← hSum]
    exact Finset.single_le_sum
      (f := fun l ↦ ∫ x, G l x * ‖(R l).val x‖ ^ 2 ∂exchangeSectorMeasure SpeciesVolume l.val)
      (fun l _ ↦ integral_nonneg (hPos l)) (Finset.mem_univ k)
  have hInt := integrable_weighted_norm_sq (G k) (hG k) (hG₀ k) (hGD k) (R k).val
  filter_upwards [(integral_eq_zero_iff_of_nonneg (hPos k) hInt).mp hK] with x hx
  change G k x * ‖(R k).val x‖ ^ 2 = 0 at hx
  rcases mul_eq_zero.mp hx with hx | hx
  · right
    intro i j hij
    refine le_antisymm ?_ (h₀ _ _)
    have hj : w (x s i) (x s j) ≤ ∑ j' : Fin (k.val s), if i = j' then 0 else w (x s i) (x s j') := by
      simpa only [hij, ite_false] using
        (Finset.single_le_sum (f := fun j' ↦ if i = j' then 0 else w (x s i) (x s j'))
          (fun j' _ ↦ by split <;> first | exact le_rfl | exact h₀ _ _) (Finset.mem_univ j))
    have hi : (∑ j' : Fin (k.val s), if i = j' then 0 else w (x s i) (x s j')) ≤ G k x :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin (k.val s), if i' = j' then 0 else w (x s i') (x s j'))
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ by split <;> first | exact le_rfl | exact h₀ _ _)
        (Finset.mem_univ i)
    exact (hj.trans hi).trans_eq hx
  · exact Or.inl (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

set_option maxHeartbeats 1600000 in
/-- Native exclusion of the two live-species hard-core indicators puts
both reblocked coordinate arms in their ordinary hard-sphere domains. -/
theorem exchangeFillingNative_reblock_ae_liveHardSphereDomains
    (d : ℝ) (V : Lp ℂ 2 OutputVolume)
    (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂OutputVolume, V (x ∘ σ) = V x)
    (hPair : ∀ᵐ x ∂OutputVolume, ∀ i j, i ≠ j → exchangeFillingNativeHardCorePair d (x i) (x j) ≠ 0 → V x = 0) :
    let W := exchangeFillingNativeTagging L M V
    let hW := exchangeFillingNativeTagging_preserves_symmetry L M V hSym
    let A := exchangeFillingAssignmentIsometry SpeciesVolume W
    let hA := exchangeFillingAssignmentIsometry_mem_bosonic SpeciesVolume W hW
    let R := exchangeBosonicReblock SpeciesVolume ⟨A, hA⟩
    ∀ k : Occ, ∀ᵐ x ∂exchangeSectorMeasure SpeciesVolume k.val, (R k).val x = 0 ∨
      x (some false) ∈ hardSphereDomain ⟨k.val (some false), L⟩ d ∧
      x (some true) ∈ hardSphereDomain ⟨k.val (some true), M⟩ d := by
  intro W hW A hA R
  let w (S : SideLength) (x y : Torus S) := if torusDistance S x y ≤ d then (1 : ℝ) else 0
  have hw (S : SideLength) : Measurable (Function.uncurry (w S)) :=
    Measurable.ite (measurableSet_le (continuous_torusDistance S).measurable measurable_const)
      measurable_const measurable_const
  have hw₀ (S : SideLength) (x y : Torus S) : 0 ≤ w S x y := by unfold w; split <;> norm_num
  have hw₁ (S : SideLength) (x y : Torus S) : w S x y ≤ 1 := by unfold w; split <;> norm_num
  have hL (x y : Point) : exchangeFillingNativeArmPairWeight (some false) (w L) x y ≠ 0 →
      exchangeFillingNativeHardCorePair d x y ≠ 0 := by
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
      try exact fun h ↦ (h rfl).elim
    by_cases h : torusDistance L x y ≤ d <;>
      simp [w, exchangeFillingNativeArmPairWeight, exchangeFillingNativeHardCorePair,
        exchangeFillingRetainedPairWeight, h]
  have hM (x y : Point) : exchangeFillingNativeArmPairWeight (some true) (w M) x y ≠ 0 →
      exchangeFillingNativeHardCorePair d x y ≠ 0 := by
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
      try exact fun h ↦ (h rfl).elim
    by_cases h : torusDistance M x y ≤ d <;>
      simp [w, exchangeFillingNativeArmPairWeight, exchangeFillingNativeHardCorePair,
        exchangeFillingRetainedPairWeight, h]
  have hPhys := exchangeFillingNative_reblock_ae_noArmPair (L := L) (M := M) (some false) (w L)
    (hw L) zero_le_one (hw₀ L) (hw₁ L) V hSym
    (hPair.mono fun x hx i j hij h ↦ hx i j hij (hL (x i) (x j) h))
  have hAux := exchangeFillingNative_reblock_ae_noArmPair (L := L) (M := M) (some true) (w M)
    (hw M) zero_le_one (hw₀ M) (hw₁ M) V hSym
    (hPair.mono fun x hx i j hij h ↦ hx i j hij (hM (x i) (x j) h))
  intro k
  filter_upwards [hPhys k, hAux k] with x hx hy
  rcases hx with hx | hx
  · exact Or.inl hx
  rcases hy with hy | hy
  · exact Or.inl hy
  right
  constructor
  · apply (mem_hardSphereDomain_iff_ne ⟨k.val (some false), L⟩ d _).2
    intro i j hij
    by_contra! h
    have hh := hx i j hij
    simp [w, h] at hh
  · apply (mem_hardSphereDomain_iff_ne ⟨k.val (some true), M⟩ d _).2
    intro i j hij
    by_contra! h
    have hh := hy i j hij
    simp [w, h] at hh

end
end BoseEinstein
