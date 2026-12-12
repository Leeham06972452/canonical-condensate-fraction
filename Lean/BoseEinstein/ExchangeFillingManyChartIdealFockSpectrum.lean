import BoseEinstein.ExchangeFillingManyChartIdealInputEntropy
import BoseEinstein.ExchangeFillingBoundedOutputEnergy
import BoseEinstein.CanonicalHusimiFockLift

/-! The massive ideal input law regrouped in the original periodic occupation sectors. -/
namespace BoseEinstein

open scoped BigOperators Classical InnerProductSpace
noncomputable section

open private occupationBasis_summable_kineticDiagonal from BoseEinstein.ExchangeFillingManyChartIdealGibbsInput
open private boundedFormOfKineticDiagonal boundedFormOfKineticDiagonal_wave from BoseEinstein.ExchangeFillingBoundedColumnWave

private def idealFockOccupationWeight (M : SideLength) (β u : ℝ) (n : ℕ) (i : Occupation n) : ℝ :=
  displacedThermalWeight M β u (grandOccupationZeroModeEquiv ⟨n, i⟩)

private def idealFockOccupationNumberWeight (M : SideLength) (β u : ℝ) (n : ℕ) : ℝ :=
  ∑' i, idealFockOccupationWeight M β u n i

private theorem idealFockOccupationWeight_pos (M : SideLength) (β u : ℝ) (n : ℕ) (i : Occupation n) :
    0 < idealFockOccupationWeight M β u n i := displacedThermalWeight_pos M β u _

private theorem hasSum_idealFockOccupationWeight (M : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasSum (fun a : Σ n, Occupation n ↦ idealFockOccupationWeight M β u a.1 a.2) 1 :=
  grandOccupationZeroModeEquiv.hasSum_iff.mpr (displacedThermalWeight_hasSum M hβ hu)

private theorem summable_idealFockOccupationWeight (M : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (n : ℕ) :
    Summable (idealFockOccupationWeight M β u n) :=
  ((summable_sigma_of_nonneg (fun a : Σ n, Occupation n ↦ (idealFockOccupationWeight_pos M β u a.1 a.2).le)).mp
    (hasSum_idealFockOccupationWeight M hβ hu).summable).1 n

private theorem idealFockOccupationNumberWeight_pos (M : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (n : ℕ) :
    0 < idealFockOccupationNumberWeight M β u n := by
  let i : Occupation n := assignmentOccupation (fun _ ↦ 0)
  exact (idealFockOccupationWeight_pos M β u n i).trans_le
    (le_hasSum (summable_idealFockOccupationWeight M hβ hu n).hasSum i
      (fun a _ ↦ (idealFockOccupationWeight_pos M β u n a).le))

private theorem hasSum_idealFockOccupationNumberWeight (M : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasSum (idealFockOccupationNumberWeight M β u) 1 := by
  let h := hasSum_idealFockOccupationWeight M hβ hu
  have hS := (summable_sigma_of_nonneg (fun a : Σ n, Occupation n ↦ (idealFockOccupationWeight_pos M β u a.1 a.2).le)).mp
    h.summable
  have h' := hS.2.hasSum.sigma_of_hasSum (fun n ↦ (hS.1 n).hasSum) h.summable
  exact (h'.unique h) ▸ hS.2.hasSum

private theorem summable_idealFockOccupationNumberWeight_mul_number (M : SideLength) {β u : ℝ}
    (hβ : 0 < β) (hu : 0 < u) : Summable (fun n ↦ idealFockOccupationNumberWeight M β u n * (n : ℝ)) := by
  let f (a : Σ n, Occupation n) := idealFockOccupationWeight M β u a.1 a.2 * (a.1 : ℝ)
  have hF := (idealExchangeInputFreeEnergy_eq M hβ hu).2.1.comp_injective grandOccupationZeroModeEquiv.injective
  have h : Summable f := hF.congr fun a ↦ by
    change _ * (idealExchangeInputNumber (grandOccupationZeroModeEquiv a) : ℝ) = f a
    rw [idealExchangeInputNumber, Equiv.symm_apply_apply]
    rfl
  have hS := (summable_sigma_of_nonneg (f := f) (fun a ↦ mul_nonneg
    (idealFockOccupationWeight_pos M β u a.1 a.2).le (Nat.cast_nonneg _))).mp h
  simpa only [f, tsum_mul_right, idealFockOccupationNumberWeight] using hS.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private def idealFockOccupationState (M : SideLength) (w : BoundedRepulsion) (n : ℕ) (i : Occupation n) :
    hilbertFormDomain ⟨n, M⟩ (.bounded w) :=
  let b : Box := ⟨n, M⟩
  boundedFormOfKineticDiagonal b w ((occupationBasis b) i) (occupationBasis_summable_kineticDiagonal b i)

private theorem idealFockOccupationState_wave (M : SideLength) (w : BoundedRepulsion) (n : ℕ) (i : Occupation n) :
    formEmbedding ⟨n, M⟩ (.bounded w) (idealFockOccupationState M w n i) = occupationBasis ⟨n, M⟩ i :=
  boundedFormOfKineticDiagonal_wave _ _ _ _

private theorem idealFockOccupationState_kinetic (M : SideLength) (w : BoundedRepulsion) (n : ℕ) (i : Occupation n) :
    (∑ d : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (idealFockOccupationState M w n i).val).2 d‖ ^ 2) =
      occupationKineticEnergy M i := by
  have h := formEmbedding_kinetic_hasSum ⟨n, M⟩ (.bounded w) (idealFockOccupationState M w n i)
  rw [idealFockOccupationState_wave] at h
  rw [← h.tsum_eq]
  rw [tsum_eq_single i]
  · simp [HilbertBasis.repr_self]
  · intro j hj
    simp [HilbertBasis.repr_self, hj]

set_option maxHeartbeats 1000000 in
private theorem summable_idealFockOccupationState_energy (M : SideLength) (w : BoundedRepulsion)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (n : ℕ) : Summable (fun i : Occupation n ↦
      idealFockOccupationWeight M β u n i * quadraticEnergy ⟨n, M⟩ (.bounded w)
        (hilbertJetEquiv ⟨n, M⟩ (idealFockOccupationState M w n i).val)) := by
  obtain ⟨B, hB, hBound⟩ := exists_exchangeFillingBoundedColumnEnergy_le M w
  let e (i : Occupation n) := grandOccupationZeroModeEquiv ⟨n, i⟩
  have hE : Function.Injective e := fun _ _ h ↦ (Sigma.mk.inj_iff.mp (grandOccupationZeroModeEquiv.injective h)).2.eq
  have hKin : Summable (fun i : Occupation n ↦ idealFockOccupationWeight M β u n i * occupationKineticEnergy M i) := by
    have h := ((idealExchangeInputFreeEnergy_eq M hβ hu).1.comp_injective hE).mul_left rescaledKineticCoefficient⁻¹
    refine h.congr fun i ↦ ?_
    change rescaledKineticCoefficient⁻¹ * (idealFockOccupationWeight M β u n i * idealExchangeInputKinetic M (e i)) = _
    unfold idealExchangeInputKinetic
    rw [show grandOccupationZeroModeEquiv.symm (e i) = ⟨n, i⟩ from grandOccupationZeroModeEquiv.symm_apply_apply _]
    field_simp [rescaledKineticCoefficient_pos.ne']
  have h := hKin.add ((summable_idealFockOccupationWeight M hβ hu n).mul_right (B * (n : ℝ) ^ 2))
  apply h.of_nonneg_of_le
  · exact fun i ↦ mul_nonneg (idealFockOccupationWeight_pos M β u n i).le (quadraticEnergy_nonneg _ _ _)
  · intro i
    have h' := mul_le_mul_of_nonneg_left (hBound n (idealFockOccupationState M w n i))
      (idealFockOccupationWeight_pos M β u n i).le
    simpa only [idealFockOccupationState_kinetic, idealFockOccupationState_wave,
      (occupationBasis ⟨n, M⟩).orthonormal.norm_eq_one, one_pow, mul_one, mul_add, Pi.add_apply] using h'

/-- The auxiliary factors have the actual massive ideal weights and actual
occupation basis vectors. The bounded form is used for the input wave domain. -/
def manyChartIdealInputFock (M : SideLength) (w : BoundedRepulsion) {β u : ℝ}
    (hβ : 0 < β) (hu : 0 < u) : FockSpectralTrial M (.bounded w) where
  numberWeight := idealFockOccupationNumberWeight M β u
  numberWeight_nonneg n := (idealFockOccupationNumberWeight_pos M hβ hu n).le
  numberWeight_sum := hasSum_idealFockOccupationNumberWeight M hβ hu
  number_summable := summable_idealFockOccupationNumberWeight_mul_number M hβ hu
  sector n hn :=
    { Index := Occupation n
      state := idealFockOccupationState M w n
      orthonormal_state := by
        rw [show formEmbedding ⟨n, M⟩ (.bounded w) ∘ idealFockOccupationState M w n = occupationBasis ⟨n, M⟩ from
          funext (idealFockOccupationState_wave M w n)]
        exact (occupationBasis ⟨n, M⟩).orthonormal
      weight := fun i ↦ idealFockOccupationWeight M β u n i / idealFockOccupationNumberWeight M β u n
      weight_nonneg := fun i ↦ div_nonneg (idealFockOccupationWeight_pos M β u n i).le hn.le
      weight_sum := by
        have hv : HasSum (idealFockOccupationWeight M β u n) (idealFockOccupationNumberWeight M β u n) :=
          (summable_idealFockOccupationWeight M hβ hu n).hasSum
        simpa only [div_self hn.ne'] using hv.div_const (idealFockOccupationNumberWeight M β u n)
      energy_summable := by
        refine ((summable_idealFockOccupationState_energy M w hβ hu n).div_const
          (idealFockOccupationNumberWeight M β u n)).congr fun i ↦ ?_
        ring }

/-- The exact original massive ideal label in the number-diagonal Fock spectrum. -/
def manyChartIdealInputFockIndex (M : SideLength) (w : BoundedRepulsion) {β u : ℝ}
    (hβ : 0 < β) (hu : 0 < u) (x : ℕ × ExcitedOccupation) : (manyChartIdealInputFock M w hβ hu).FullSpectralIndex :=
  let a := grandOccupationZeroModeEquiv.symm x
  ⟨⟨a.1, idealFockOccupationNumberWeight_pos M hβ hu a.1⟩, a.2⟩

theorem manyChartIdealInputFockIndex_injective (M : SideLength) (w : BoundedRepulsion) {β u : ℝ}
    (hβ : 0 < β) (hu : 0 < u) : Function.Injective (manyChartIdealInputFockIndex M w hβ hu) := by
  intro x y h
  apply grandOccupationZeroModeEquiv.symm.injective
  exact congrArg (fun a : (manyChartIdealInputFock M w hβ hu).FullSpectralIndex ↦ (⟨a.1.val, a.2⟩ : Σ n, Occupation n)) h

theorem manyChartIdealInputFockIndex_weight (M : SideLength) (w : BoundedRepulsion) {β u : ℝ}
    (hβ : 0 < β) (hu : 0 < u) (x : ℕ × ExcitedOccupation) :
    (manyChartIdealInputFock M w hβ hu).fullSpectralWeight (manyChartIdealInputFockIndex M w hβ hu x) =
      displacedThermalWeight M β u x := by
  let a := grandOccupationZeroModeEquiv.symm x
  change idealFockOccupationNumberWeight M β u a.1 *
    (idealFockOccupationWeight M β u a.1 a.2 / idealFockOccupationNumberWeight M β u a.1) = _
  rw [mul_comm, div_mul_cancel₀ _ (idealFockOccupationNumberWeight_pos M hβ hu a.1).ne']
  change displacedThermalWeight M β u (grandOccupationZeroModeEquiv (grandOccupationZeroModeEquiv.symm x)) = _
  rw [Equiv.apply_symm_apply]

end
end BoseEinstein
