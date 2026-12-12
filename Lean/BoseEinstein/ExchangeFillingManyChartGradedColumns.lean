import BoseEinstein.ExchangeFillingManyChartOccupationAmbient
import BoseEinstein.ExchangeFillingOccupationArmSplit

/-! Partial-trace coordinates with exact particle number in every native arm. -/
namespace BoseEinstein

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace
noncomputable section

open private exchangeReindexWave exchangeReindexWave_apply norm_exchangeReindexWave
  occupationReducedExpectation_exchangeProjector from BoseEinstein.LocalExchangeEntropyMarginals

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]
variable (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]
variable {I : S → ℕ → Type*} [∀ s n, Countable (I s n)]
local notation "OneArm[" s "," n "]" => Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ s)
local notation "ArmMode[" s "]" => Σ n, I s n

private abbrev GradedBases (I : S → ℕ → Type*) :=
  ∀ (s : S) (n : ℕ), HilbertBasis (I s n) ℂ (OneArm[s,n])

local notation "Basis" => GradedBases μ I

/-- The true spectator column for the numbers and spectator modes indicated
by the joint spectral coordinate. -/
def exchangeFillingGradedColumn (B : Basis) (s : S) (ψ : ExchangeFillingOccupationAmbient μ)
    (i : ∀ t, ArmMode[t]) : OneArm[s,(i s).1] :=
  let k (t : S) := (i t).1
  let C := exchangeFillingProductBasis (fun t : {t : S // t ≠ s} ↦ Measure.pi fun _ : Fin (k t.val) ↦ μ t.val)
    (fun t ↦ B t.val (k t.val))
  localExchangeOutputColumn (exchangeSectorArmWave μ k s (ψ k)) (C (fun t ↦ (i t.val).2))

set_option backward.isDefEq.respectTransparency false in
/-- Reading the common occupation basis along one arm gives the scalar
coefficient of the very same spectator column used in the position readout. -/
theorem exchangeFillingOccupationBasis_repr_gradedColumn (B : Basis) (s : S)
    (ψ : ExchangeFillingOccupationAmbient μ) (i : ∀ t, ArmMode[t]) :
    (exchangeFillingOccupationBasis μ B).repr ψ i =
      ⟪B s (i s).1 (i s).2, exchangeFillingGradedColumn μ B s ψ i⟫_ℂ := by
  let k (t : S) := (i t).1
  let η (t : S) := Measure.pi fun _ : Fin (k t) ↦ μ t
  let D (t : S) := B t (k t)
  let j (t : S) := (i t).2
  have h := exchangeFillingProductBasis_split_repr η D s (ψ k) (j s) (fun t ↦ j t.val)
  have hIndex : (Equiv.piSplitAt s (fun t ↦ I t (k t))).symm (j s, fun t ↦ j t.val) = j :=
    (Equiv.piSplitAt s (fun t ↦ I t (k t))).symm_apply_apply j
  rw [hIndex] at h
  simp only [HilbertBasis.repr_apply_apply, localExchangeProductBasis_apply,
    ← inner_localExchangeOutputColumn] at h
  rw [exchangeFillingOccupationBasis_repr]
  rw [HilbertBasis.repr_apply_apply]
  exact h

/-- Scalar coefficient read from the exact sector wave of the selected arm. -/
def exchangeFillingGradedColumnCoefficient (B : Basis) (s : S) (ψ : ExchangeFillingOccupationAmbient μ)
    (i : ∀ t, ArmMode[t]) : ℂ :=
  ⟪B s (i s).1 (i s).2, exchangeFillingGradedColumn μ B s ψ i⟫_ℂ

set_option maxHeartbeats 950000 in
/-- A reduced weight is exactly the weighted sum of the indicated actual
spectator-column coefficients, including all possible spectator numbers. -/
theorem localExchangeMarginalWeight_gradedColumn {J : Type*} (B : Basis) (s : S)
    (ψ : J → ExchangeFillingOccupationAmbient μ) (p : J → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hP : Summable p) (hψ : ∀ a, ‖ψ a‖ ≤ 1) (i : ArmMode[s]) :
    localExchangeMarginalWeight (exchangeFillingOccupationBasis μ B) ψ p
      (Equiv.piSplitAt s (fun t ↦ ArmMode[t])).symm i =
      (∑' a, p a * ∑' j : ∀ t : {t : S // t ≠ s}, ArmMode[t.val],
        ‖exchangeFillingGradedColumnCoefficient μ B s (ψ a)
          ((Equiv.piSplitAt s (fun t ↦ ArmMode[t])).symm (i, j))‖ ^ 2) := by
  let e := (Equiv.piSplitAt s (fun t ↦ ArmMode[t])).symm
  let D := exchangeFillingOccupationBasis μ B
  let W := fun a ↦ exchangeReindexWave e (D.repr (ψ a))
  have hW (a : J) : ‖W a‖ ≤ 1 := by
    dsimp only [W]
    rw [norm_exchangeReindexWave, D.repr.norm_map]
    exact hψ a
  have hCoef (a : J) (j : ∀ t : {t : S // t ≠ s}, ArmMode[t.val]) :
      W a (i, j) = exchangeFillingGradedColumnCoefficient μ B s (ψ a) (e (i, j)) := by
    change exchangeReindexWave e (D.repr (ψ a)) (i, j) = _
    rw [exchangeReindexWave_apply]
    exact exchangeFillingOccupationBasis_repr_gradedColumn μ B s (ψ a) (e (i, j))
  unfold localExchangeMarginalWeight
  rw [restrictOccupationExpectation_mixed_apply p W hp hP hW]
  simp_rw [occupationReducedExpectation_exchangeProjector, hCoef, ← Complex.ofReal_mul]
  have hS : Summable (fun a ↦ p a * ∑' j : ∀ t : {t : S // t ≠ s}, ArmMode[t.val], ‖W a (i, j)‖ ^ 2) := by
    have hN (a : J) := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (W a)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hN
    have hRow (a : J) : (∑' j : ∀ t : {t : S // t ≠ s}, ArmMode[t.val], ‖W a (i, j)‖ ^ 2) ≤ 1 := by
      let E (j : ∀ t : {t : S // t ≠ s}, ArmMode[t.val]) := (i, j)
      have hE : Function.Injective E := fun _ _ h ↦ congrArg Prod.snd h
      calc
        _ ≤ ∑' z, ‖W a z‖ ^ 2 := Summable.tsum_le_tsum_of_inj E hE
          (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) ((hN a).summable.comp_injective hE) (hN a).summable
        _ = ‖W a‖ ^ 2 := (hN a).tsum_eq
        _ ≤ 1 := by nlinarith only [hW a, norm_nonneg (W a)]
    apply hP.of_nonneg_of_le
    · exact fun a ↦ mul_nonneg (hp a) (tsum_nonneg fun _ ↦ sq_nonneg _)
    · exact fun a ↦ mul_le_of_le_one_right (hp a) (hRow a)
  have hS' := hS.congr fun a ↦ congrArg (p a * ·) (tsum_congr fun j ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hCoef a j))
  exact Complex.reCLM.map_tsum (hS'.hasSum.mapL Complex.ofRealCLM).summable

end
end BoseEinstein
