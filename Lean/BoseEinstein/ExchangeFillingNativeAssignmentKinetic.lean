import BoseEinstein.ExchangeFillingNativeGibbsTotalKinetic
import BoseEinstein.ExchangeFillingNativeOccupationWave

/-! Disintegration of native output derivatives by their actual species assignments. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

open private measurePreserving_exchangeFillingNativeOfTagged_pi from BoseEinstein.ExchangeFillingNativeOccupationWave
open private exchangeAssignment_quasiMeasurePreserving from BoseEinstein.ExchangeFillingSpeciesDisintegrationWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L M : SideLength)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))
local notation "nativeVolume" => Measure.pi fun _ : ι ↦ pointVolume
local notation "NativeWave" => Lp ℂ 2 nativeVolume
local notation "BranchPositions" => fun d : ι → Option Bool ↦
  ExchangeAssignmentPositions (exchangeFillingOutputTorus L M) d
local notation "branchVolume" => fun d : ι → Option Bool ↦ Measure.pi fun i ↦ SpeciesVolume (d i)

/-- The actual species assignment restriction of a native output wave. -/
def exchangeFillingNativeAssignmentRestriction : NativeWave →ₗᵢ[ℂ] ExchangeLabelledWaves (I := ι) SpeciesVolume :=
  (exchangeFillingAssignmentIsometry SpeciesVolume).comp (exchangeFillingNativeTagging L M)

/-- Reinsert a branch's coordinates with their actual physical,
auxiliary or discarded species tag. -/
def exchangeFillingNativeAssignmentEmbed (d : ι → Option Bool) (x : BranchPositions d) : ι → Point :=
  fun i ↦ exchangeFillingNativeOfTagged L M ⟨d i, x i⟩

theorem exchangeFillingNativeAssignmentRestriction_ae (u : NativeWave) (d : ι → Option Bool) :
    exchangeFillingNativeAssignmentRestriction L M u d =ᵐ[branchVolume d]
      fun x ↦ u (exchangeFillingNativeAssignmentEmbed L M d x) := by
  have hTag := Lp.coeFn_compMeasurePreserving u (measurePreserving_exchangeFillingNativeOfTagged_pi (ι := ι) L M)
  refine (exchangeFillingAssignmentIsometry_ae SpeciesVolume (exchangeFillingNativeTagging L M u) d).trans ?_
  exact (exchangeAssignment_quasiMeasurePreserving SpeciesVolume d).ae hTag

/-- The squared norms of all restricted wave components sum to the
original native squared norm. This applies to each derivative as well
as to the undifferentiated wave. -/
theorem sum_norm_sq_exchangeFillingNativeAssignmentRestriction (u : NativeWave) :
    (∑ d, ‖exchangeFillingNativeAssignmentRestriction L M u d‖ ^ 2) = ‖u‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num)
    (exchangeFillingNativeAssignmentRestriction L M u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype, LinearIsometry.norm_map] using h.symm

/-- Cartesian shift within a single output species torus. -/
def exchangeFillingOutputSpeciesShift (j : Fin 3) (t : ℝ) (s : Option Bool) :
    exchangeFillingOutputTorus L M s → exchangeFillingOutputTorus L M s :=
  match s with
  | none => fun x : Torus M ↦ x + exchangeTorusShift M j t
  | some false => fun x : Torus L ↦ x + exchangeTorusShift L j t
  | some true => fun x : Torus M ↦ x + exchangeTorusShift M j t

omit [Fintype ι] [DecidableEq ι] in
private theorem exchangeFillingNativeOfTagged_shift (j : Fin 3) (t : ℝ) (s : Option Bool)
    (x : exchangeFillingOutputTorus L M s) :
    exchangeFillingShiftPoint j t (exchangeFillingNativeOfTagged L M ⟨s, x⟩) =
      exchangeFillingNativeOfTagged L M ⟨s, exchangeFillingOutputSpeciesShift L M j t s x⟩ := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

omit [Fintype ι] in
private theorem exchangeFillingNativeAssignmentEmbed_update
    (d : ι → Option Bool) (x : BranchPositions d) (a : ι) (j : Fin 3) (t : ℝ) :
    exchangeFillingShiftAt a j t (exchangeFillingNativeAssignmentEmbed L M d x) =
      exchangeFillingNativeAssignmentEmbed L M d
        (Function.update x a (exchangeFillingOutputSpeciesShift L M j t (d a) (x a))) := by
  funext i
  by_cases hi : i = a
  · subst i
    simp only [exchangeFillingShiftAt, Function.update_self, exchangeFillingNativeAssignmentEmbed]
    exact exchangeFillingNativeOfTagged_shift L M j t (d a) (x a)
  · simp only [exchangeFillingShiftAt, exchangeFillingNativeAssignmentEmbed, Function.update_of_ne hi]

omit [Fintype ι] in
/-- A native directional derivative restricts to differentiation on
the same label's own species torus. -/
theorem exchangeFillingDirectionalDerivative_assignment (V : (ι → Point) → ℂ)
    (d : ι → Option Bool) (a : ι) (j : Fin 3) (x : BranchPositions d) :
    exchangeFillingDirectionalDerivative a j V (exchangeFillingNativeAssignmentEmbed L M d x) =
      deriv (fun t ↦ V (exchangeFillingNativeAssignmentEmbed L M d
        (Function.update x a (exchangeFillingOutputSpeciesShift L M j t (d a) (x a))))) 0 := by
  unfold exchangeFillingDirectionalDerivative
  simp_rw [exchangeFillingNativeAssignmentEmbed_update]

end
end BoseEinstein
