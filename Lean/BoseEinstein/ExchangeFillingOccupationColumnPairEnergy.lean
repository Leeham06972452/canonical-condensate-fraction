import BoseEinstein.ExchangeFillingNativePairOccupation
import BoseEinstein.ExchangeFillingOccupationArmSymmetry
import BoseEinstein.ExchangeFillingOutputPositionTrial

/-! Pair energy through the actual selected-species spectator partial trace. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section

open private inner_boundedRealMultiplication_re from BoseEinstein.LocalExchangeOutputMarginalPosition
open private summable_exchangePosition_pairing from BoseEinstein.ExchangeFillingOutputPositionTrial

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]
variable (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]

set_option maxHeartbeats 1300000 in
/-- A bounded nonnegative selected-arm observable is exactly its weighted
position trace over the actual spectator partial-trace columns. -/
theorem integral_exchangeSectorArmWave_eq_sum_column_position
    (k : S → ℕ) (s : S) (u : ExchangeSectorL2 μ k) {I J : Type*} [Countable I] [Countable J]
    (A : HilbertBasis I ℂ (Lp ℂ 2 (Measure.pi fun _ : Fin (k s) ↦ μ s)))
    (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ k s)))
    (g : (Fin (k s) → X s) → ℝ) (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {D : ℝ} (hgD : ∀ x, g x ≤ D) :
    let F := exchangeSectorArmWave μ k s u
    (∫ x, g (x s) * ‖u x‖ ^ 2 ∂exchangeSectorMeasure μ k) =
      ∑' j, ∫ x, g x * ‖localExchangeOutputColumn F (B j) x‖ ^ 2 ∂(Measure.pi fun _ : Fin (k s) ↦ μ s) := by
  intro F
  let ν := Measure.pi fun _ : Fin (k s) ↦ μ s
  let ξ := exchangeSectorSpectatorMeasure μ k s
  let e := exchangeSectorArmSplit (X := X) k s
  let z (j : J) := localExchangeOutputColumn F (B j)
  have hMp := measurePreserving_exchangeSectorArmSplit μ k s
  have hInv := hMp.symm e
  have hU := exchangeSectorArmWave_ae μ k s u
  have hTrace : (∫ xy, g xy.1 * ‖F xy‖ ^ 2 ∂(ν.prod ξ)) =
      ∫ x, g (x s) * ‖u x‖ ^ 2 ∂exchangeSectorMeasure μ k := by
    let p (x : ExchangeSectorPositions X k) := g (x s) * ‖u x‖ ^ 2
    calc
      _ = ∫ xy, p (e.symm xy) ∂(ν.prod ξ) := by
        apply integral_congr_ae
        filter_upwards [hU] with xy hxy
        change F xy = u (e.symm xy) at hxy
        rw [hxy]
        have hFst : (e.symm xy) s = xy.1 := congrArg Prod.fst (e.apply_symm_apply xy)
        simp only [p, hFst]
      _ = _ := hInv.integral_comp e.symm.measurableEmbedding p
  rw [← hTrace]
  have hgLp : MemLp (fun x ↦ (g x : ℂ)) ∞ ν := by
    apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable D
    apply Eventually.of_forall
    intro x
    change ‖(g x : ℂ)‖ ≤ D
    rw [Complex.norm_real, Real.norm_of_nonneg (hg₀ x)]
    exact hgD x
  let P := boundedRealMultiplication g hgLp
  have hz : Summable (fun j ↦ ‖z j‖ ^ 2) := (hasSum_localExchangeOutputColumn_norm_sq A B F).summable
  have hEval (j : J) : (⟪z j, P (z j)⟫_ℂ).re = ∫ x, g x * ‖z j x‖ ^ 2 ∂ν :=
    inner_boundedRealMultiplication_re g hgLp (z j)
  have hSum := summable_exchangePosition_pairing z (fun _ ↦ 1) (fun _ ↦ zero_le_one) P
    (by simpa only [one_mul] using hz)
  simp only [Complex.ofReal_one, one_mul] at hSum
  have h := localExchangeOutputMarginal_position A B F hg hgLp hg₀ hgD
  rw [localExchangeOutputMarginal_apply A] at h
  change Complex.reCLM (∑' j, ⟪z j, P (z j)⟫_ℂ) = _ at h
  rw [Complex.reCLM.map_tsum hSum] at h
  simpa only [Complex.reCLM_apply, hEval] using h.symm

section Native

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength}

local instance occupationColumnPairEnergyFintype (n : ℕ) : Fintype (ExchangeOccupations (Option Bool) n) :=
  Fintype.ofFinite _
local notation "Species" => exchangeFillingOutputTorus L M
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "OutputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))
local notation "Occ" => ExchangeOccupations (Option Bool) (Fintype.card ι)

/-- The ordinary sum of ordered pairs on a single Cartesian configuration. -/
def exchangeFillingOrderedPairs {X : Type*} {n : ℕ} (w : X → X → ℝ) (x : Fin n → X) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else w (x i) (x j)

/-- Periodized two-body form energy is half the ordered-pair charge. -/
theorem exchangeFillingOrderedPairs_periodize_eq_twice (b : Box) (v : BoundedRepulsion) (x : Configuration b) :
    exchangeFillingOrderedPairs (fun y z ↦ v.periodize b.side (y - z)) x = 2 * (Interaction.bounded v).pairEnergy b x := by
  rw [twice_boundedPairEnergy]
  unfold exchangeFillingOrderedPairs
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h]

set_option maxHeartbeats 1200000 in
/-- The native labelled pair expectation equals the true spectator
column sum in every measured occupation block of the selected arm. -/
theorem integral_exchangeFillingNativeArmOrderedPairs_eq_sum_columns
    (s : Option Bool) (w : Species s → Species s → ℝ) (hw : Measurable (Function.uncurry w))
    {D : ℝ} (hD : 0 ≤ D) (h₀ : ∀ x y, 0 ≤ w x y) (h₁ : ∀ x y, w x y ≤ D)
    (V : Lp ℂ 2 OutputVolume) (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂OutputVolume, V (x ∘ σ) = V x)
    {I J : Occ → Type*} [∀ k, Countable (I k)] [∀ k, Countable (J k)]
    (A : ∀ k : Occ, HilbertBasis (I k) ℂ (Lp ℂ 2 (Measure.pi fun _ : Fin (k.val s) ↦ SpeciesVolume s)))
    (B : ∀ k : Occ, HilbertBasis (J k) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure SpeciesVolume k.val s))) :
    let W := exchangeFillingNativeTagging L M V
    let hW := exchangeFillingNativeTagging_preserves_symmetry L M V hSym
    let G := exchangeFillingAssignmentIsometry SpeciesVolume W
    let hG := exchangeFillingAssignmentIsometry_mem_bosonic SpeciesVolume W hW
    let R := exchangeBosonicReblock SpeciesVolume ⟨G, hG⟩
    (∫ x, exchangeFillingNativeArmOrderedPairs s w x * ‖V x‖ ^ 2 ∂OutputVolume) =
      ∑ k : Occ, ∑' j : J k, ∫ x, exchangeFillingOrderedPairs w x *
        ‖localExchangeOutputColumn (exchangeSectorArmWave SpeciesVolume k.val s (R k).val) (B k j) x‖ ^ 2
          ∂(Measure.pi fun _ : Fin (k.val s) ↦ SpeciesVolume s) := by
  intro W hW G hG R
  refine (integral_exchangeFillingNativeArmOrderedPairs_eq_reblock s w hw hD h₀ h₁ V hSym).symm.trans ?_
  change (∑ k : Occ, ∫ x, exchangeFillingOccupationArmOrderedPairs s w k x * ‖(R k).val x‖ ^ 2
    ∂exchangeSectorMeasure SpeciesVolume k.val) = _
  apply Finset.sum_congr rfl
  intro k _
  let g := exchangeFillingOrderedPairs (n := k.val s) w
  have hg : Measurable g := by
    apply Finset.measurable_sum _
    intro i _
    apply Finset.measurable_sum _
    intro j _
    by_cases h : i = j
    · simp [h]
    · simp only [h, ite_false]
      have hEval : Measurable (fun x : Fin (k.val s) → Species s ↦ (x i, x j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hw.comp hEval
  have hg₀ (x : Fin (k.val s) → Species s) : 0 ≤ g x :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split <;> first | exact le_rfl | exact h₀ _ _
  have hgD (x : Fin (k.val s) → Species s) : g x ≤ ∑ _ : Fin (k.val s), ∑ _ : Fin (k.val s), D :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by split <;> first | exact hD | exact h₁ _ _
  exact integral_exchangeSectorArmWave_eq_sum_column_position SpeciesVolume k.val s (R k).val
    (A k) (B k) g hg hg₀ hgD

end Native

end
end BoseEinstein
