import BoseEinstein.DisplacedThermalTrial
import BoseEinstein.IdealAnnulusPartition
import BoseEinstein.HilbertDiagonal
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The spectrum of a displaced massive ideal state
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The shifted oscillator eigenbasis, together with the unchanged basis
on the excited modes. -/
def displacedThermalEigenbasis (U : OccupationAmplitudes ℕ ≃ₗᵢ[ℂ] OccupationAmplitudes ℕ) :
    HilbertBasis (ℕ × ExcitedOccupation) ℂ (OccupationAmplitudes (ℕ × ExcitedOccupation)) :=
  HilbertBasis.ofRepr (occupationUnitaryLift U).symm

theorem displacedThermalEigenbasis_apply (U : OccupationAmplitudes ℕ ≃ₗᵢ[ℂ] OccupationAmplitudes ℕ)
    (x : ℕ × ExcitedOccupation) : displacedThermalEigenbasis U x =
      occupationUnitaryLift U (lp.single 2 x 1) := by
  classical
  exact ((displacedThermalEigenbasis U).repr_symm_single x).symm

/-- The Boltzmann probability of the occupation labelling a shifted
eigenvector. It depends only on the reference Hamiltonian. -/
def displacedThermalWeight (L : SideLength) (β m : ℝ) (x : ℕ × ExcitedOccupation) : ℝ :=
  let n := (grandOccupationZeroModeEquiv.symm x).2
  Real.exp (-(massiveIdealLogPartition L β m) -
    ∑ k ∈ n.counts.support, (n.counts k : ℝ) * idealModeGap L β m k)

theorem displacedThermalWeight_pos (L : SideLength) (β m : ℝ) (x : ℕ × ExcitedOccupation) :
    0 < displacedThermalWeight L β m x := Real.exp_pos _

theorem displacedThermalWeight_eq_measured (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (x : ℕ × ExcitedOccupation) :
    displacedThermalWeight L β m x =
      (massiveIdealReference L hβ.le hm.le).real {(grandOccupationZeroModeEquiv.symm x).2.modeCounts} := by
  rw [measureReal_def, massiveIdealReference_singleton_occupation L hβ hm,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rfl

theorem displacedThermalWeight_le_one (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (x : ℕ × ExcitedOccupation) : displacedThermalWeight L β m x ≤ 1 := by
  rw [displacedThermalWeight_eq_measured L hβ hm]
  exact measureReal_le_one

private theorem massiveIdealReference_nonzero (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (k : Mode) :
    massiveIdealReference L hβ.le hm.le {q | q k ≠ 0} =
      ENNReal.ofReal (massiveIdealModeWeight L β m k) := by
  let ν := massiveIdealReference L hβ.le hm.le
  let p (j : Mode) := idealGeometricSuccess (idealModeGap L β m j)
    (idealModeGap_nonneg L hβ.le hm.le j)
  have hp : p k ≠ 0 := idealGeometricSuccess_ne_zero (mul_pos hβ
    (add_pos_of_nonneg_of_pos (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm))
  have hMap : ν.map (fun q ↦ q k) = geometricMeasure (p k) := by
    exact Measure.infinitePi_map_eval (fun j ↦ geometricMeasure (p j)) k
  have hZero : ν ((fun q : Mode → ℕ ↦ q k) ⁻¹' {0}) = ENNReal.ofReal (p k : ℝ) := by
    rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton (0 : ℕ)), hMap,
      geometricMeasure_singleton hp]
    simp
  change ν (((fun q : Mode → ℕ ↦ q k) ⁻¹' {0})ᶜ) = _
  rw [prob_compl_eq_one_sub (measurable_pi_apply k (measurableSet_singleton (0 : ℕ))), hZero,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (p k).property.1]
  simp [p, idealGeometricSuccess, massiveIdealModeWeight]

/-- A sample from the massive ideal gas has only finitely many occupied
modes almost surely. -/
theorem massiveIdealReference_ae_finite_mode_support (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    ∀ᵐ q ∂massiveIdealReference L hβ.le hm.le, (Function.support q).Finite := by
  apply ae_finite_setOfPred_mem (s := fun k : Mode ↦ {q : Mode → ℕ | q k ≠ 0})
  simp_rw [massiveIdealReference_nonzero L hβ hm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ show 0 ≤ massiveIdealModeWeight L β m k from Real.exp_nonneg _)
    (summable_massiveIdealModeWeight L hβ m)]
  exact ENNReal.ofReal_ne_top

/-- The mode spectrum is normalized before and after displacement. -/
theorem displacedThermalWeight_hasSum (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    HasSum (displacedThermalWeight L β m) 1 := by
  classical
  let ν := massiveIdealReference L hβ.le hm.le
  let F (x : ℕ × ExcitedOccupation) := (grandOccupationZeroModeEquiv.symm x).2.modeCounts
  have hF : Function.Injective F := by
    intro x y h
    apply Prod.ext
    · have h0 := congrFun h (0 : Mode)
      simpa only [F, Occupation.modeCounts, grandOccupationZeroModeEquiv_symm_counts,
        joinZeroModeCounts_zero] using h0
    · ext k
      have hk := congrFun h k.val
      simpa only [F, Occupation.modeCounts, grandOccupationZeroModeEquiv_symm_counts,
        joinZeroModeCounts_excited] using hk
  have hFull : ∀ᵐ q ∂ν, q ∈ Set.range F := by
    filter_upwards [massiveIdealReference_ae_finite_mode_support L hβ hm] with q hq
    let a := Finsupp.ofSupportFinite q hq
    let o : Σ n : ℕ, Occupation n := ⟨a.sum (fun _ n ↦ n), ⟨a, rfl⟩⟩
    refine ⟨grandOccupationZeroModeEquiv o, ?_⟩
    change (grandOccupationZeroModeEquiv.symm (grandOccupationZeroModeEquiv o)).2.modeCounts = q
    rw [Equiv.symm_apply_apply]
    change (a : Mode → ℕ) = q
    exact Finsupp.ofSupportFinite_coe (f := q)
  have hUniv : Set.range F =ᵐ[ν] Set.univ := by
    filter_upwards [hFull] with q hq
    simp [hq]
  have hUnion : (⋃ x, {F x}) = Set.range F := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_range]
    exact exists_congr (fun _ ↦ eq_comm)
  have hSum : (∑' x, ν {F x}) = 1 := by
    rw [← measure_iUnion (fun _ _ h ↦ Set.disjoint_singleton.2 (fun he ↦ h (hF he)))
      (fun _ ↦ measurableSet_singleton _), hUnion, measure_congr hUniv, measure_univ]
  have h := ENNReal.summable_toReal (f := fun x ↦ ν {F x}) (by rw [hSum]; exact ENNReal.one_ne_top)
  exact (show HasSum (fun x ↦ (ν {F x}).toReal) 1 from by
    convert h.hasSum using 1
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top ν _), hSum, ENNReal.toReal_one]).congr_fun
      (displacedThermalWeight_eq_measured L hβ hm)

/-- The displaced ideal density operator on square-summable occupation
amplitudes, obtained by keeping the Boltzmann weights in the shifted basis. -/
def displacedThermalOperator (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (U : OccupationAmplitudes ℕ ≃ₗᵢ[ℂ] OccupationAmplitudes ℕ) :
    OccupationAmplitudes (ℕ × ExcitedOccupation) →L[ℂ] OccupationAmplitudes (ℕ × ExcitedOccupation) :=
  diagonalInBasis (displacedThermalEigenbasis U) (fun x ↦ (displacedThermalWeight L β m x : ℂ))
    zero_le_one (fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (displacedThermalWeight_pos L β m x)]
      exact displacedThermalWeight_le_one L hβ hm x)

theorem displacedThermalOperator_apply_eigenbasis (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (U : OccupationAmplitudes ℕ ≃ₗᵢ[ℂ] OccupationAmplitudes ℕ)
    (x : ℕ × ExcitedOccupation) :
    displacedThermalOperator L hβ hm U (displacedThermalEigenbasis U x) =
      (displacedThermalWeight L β m x : ℂ) • displacedThermalEigenbasis U x :=
  diagonalInBasis_apply_basis _ _ _ _ _

end

end BoseEinstein
