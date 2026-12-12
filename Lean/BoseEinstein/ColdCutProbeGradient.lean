import BoseEinstein.SparseFieldTimeCut
import BoseEinstein.SmoothHardSphereLocalization
import BoseEinstein.PositionWeightedMass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Kinetic cost of the squared probe cutoff at a cold time cut

A one-body cutoff `η` gives the soft occupation `∑ η²`. Each derivative
of its exponential configuration multiplier contains the factor `η` at
that particle. The squared derivatives therefore cost at most a constant
times the soft occupation in the localized wave.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The periodized lift of a one-body probe cutoff. -/
def coldProbeLift (L : SideLength) (η : Torus L → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  η (fun j ↦ (y j : AddCircle L.val))

/-- The partial derivative of the periodized cutoff evaluated at a torus point. -/
def coldProbePartial (L : SideLength) (η : Torus L → ℝ) (j : Fin 3) (x : Torus L) : ℝ :=
  fderiv ℝ (coldProbeLift L η) (fun k ↦ liftedCoordinate L (x k)) (Pi.single j 1)

/-- The derivative of the square-root position tilt in one configuration coordinate. -/
def coldCutPartial (b : Box) (η : Torus b.side → ℝ) (z : ℝ) (p : Direction b)
    (X : Configuration b) : ℝ :=
  -z * η (X p.1) * coldProbePartial b.side η p.2 (X p.1) *
    cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) X

theorem contDiff_coldCutMultiplier (b : Box) {η : Torus b.side → ℝ}
    (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η)) (z : ℝ) :
    ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦
      (cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) (projectConfiguration b X) : ℂ)) := by
  change ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦
    (Real.exp (-z * (∑ i, (coldProbeLift b.side η (X i)) ^ 2) / 2) : ℂ))
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.exp
  apply ContDiff.div_const
  apply ContDiff.mul contDiff_const
  let f (i : Fin b.particles) (X : LiftedConfiguration b) := (coldProbeLift b.side η (X i)) ^ 2
  change ContDiff ℝ smoothOrder (fun X ↦ ∑ i ∈ Finset.univ, f i X)
  generalize (Finset.univ : Finset (Fin b.particles)) = s
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ smoothOrder (fun _ : LiftedConfiguration b ↦ (0 : ℝ)))
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hη.comp
        (ContinuousLinearMap.proj i : LiftedConfiguration b →L[ℝ] (Fin 3 → ℝ)).contDiff).pow 2).add ih

theorem coordinateDerivative_coldCutMultiplier (b : Box) {η : Torus b.side → ℝ}
    (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η)) (z : ℝ)
    (p : Direction b) (X : Configuration b) :
    coordinateDerivative b (fun Y ↦ (cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) Y : ℂ)) p X =
      (coldCutPartial b η z p X : ℂ) := by
  let Y := liftConfiguration b X
  let e : LiftedConfiguration b := Pi.single p.1 (Pi.single p.2 1)
  let A (t : ℝ) := Y + t • e
  let F (Z : LiftedConfiguration b) : ℂ := cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z)
    (projectConfiguration b Z)
  have hA : HasDerivAt A e (0 : ℝ) := by
    simpa only [A, one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add Y)
  have hA₀ : A 0 = Y := by simp only [A, zero_smul, add_zero]
  have hF₀ := contDiff_coldCutMultiplier b hη z
  have hF := ((hF₀.differentiable (by simp) (A 0)).hasFDerivAt).comp_hasDerivAt 0 hA
  have hOne (i : Fin b.particles) : HasDerivAt (fun t ↦ coldProbeLift b.side η (A t i))
      (fderiv ℝ (coldProbeLift b.side η) (Y i) (e i)) 0 := by
    let P : LiftedConfiguration b →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj i
    have hPi := P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA
    have hEta := (hη.differentiable (by simp) (A 0 i)).hasFDerivAt
    have h := hEta.comp_hasDerivAt (0 : ℝ) hPi
    simpa only [Function.comp_def, P, ContinuousLinearMap.proj_apply, hA₀] using h
  have hSum : HasDerivAt (fun t ↦ ∑ i, (coldProbeLift b.side η (A t i)) ^ 2)
      (∑ i, 2 * coldProbeLift b.side η (Y i) *
        fderiv ℝ (coldProbeLift b.side η) (Y i) (e i)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    convert (hOne i).pow 2 using 1
    simp [hA₀]
  have hX (i : Fin b.particles) : coldProbeLift b.side η (Y i) = η (X i) :=
    congrArg η (congrFun (project_liftConfiguration b X) i)
  have hSingle : (∑ i, 2 * coldProbeLift b.side η (Y i) *
      fderiv ℝ (coldProbeLift b.side η) (Y i) (e i)) =
      2 * η (X p.1) * coldProbePartial b.side η p.2 (X p.1) := by
    rw [Finset.sum_eq_single p.1]
    · rw [hX]
      simp only [e, Pi.single_eq_same]
      rfl
    · intro i _ hi
      simp [e, Pi.single_eq_of_ne hi]
    · simp
  rw [hSingle] at hSum
  have hExp := ((hSum.const_mul (-z)).div_const 2).exp
  have hOf := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hExp
  change HasDerivAt (fun t ↦ F (A t)) (fderiv ℝ F (A 0) e) 0 at hF
  have hPartial : HasDerivAt (fun t ↦ F (A t)) (coldCutPartial b η z p X : ℂ) 0 := by
    convert hOf using 1
    · rfl
    · change (↑(coldCutPartial b η z p X) : ℂ) = (↑(Real.exp _ * _) : ℂ)
      exact_mod_cast (show coldCutPartial b η z p X = _ from by
        simp only [hA₀, hX, coldCutPartial, cutFieldMultiplier, cutFieldSum]
        ring)
  rw [hA₀] at hF
  exact hF.unique hPartial

/-- Squaring the probe cutoff retains its support and the inner plateau. -/
theorem coldProbeSq_between_indicators (b : Box) {η : Torus b.side → ℝ}
    {inner outer : Set (Torus b.side)} (hη₀ : ∀ x, 0 ≤ η x) (hη₁ : ∀ x, η x ≤ 1)
    (houter : ∀ x ∉ outer, η x = 0) (hinner : ∀ x ∈ inner, η x = 1) (X : Configuration b) :
    cutProbeCount b inner X ≤ cutFieldSum b (fun x ↦ η x ^ 2) X ∧
      cutFieldSum b (fun x ↦ η x ^ 2) X ≤ cutProbeCount b outer X := by
  refine ⟨?_, ?_⟩
  · simpa only [one_mul] using cutProbeCount_le_cutFieldSum b inner (fun x ↦ η x ^ 2)
      (fun x ↦ sq_nonneg (η x)) (δ := 1) (fun x hx ↦ by rw [hinner x hx, one_pow]) X
  · apply Finset.sum_le_sum
    intro i _
    by_cases hx : X i ∈ outer
    · rw [Set.indicator_of_mem hx]
      exact pow_le_one₀ (hη₀ _) (hη₁ _)
    · change η (X i) ^ 2 ≤ outer.indicator (fun _ ↦ (1 : ℝ)) (X i)
      simp [Set.indicator_of_notMem hx, houter _ hx]

/-- The configuration gradient bound has the soft count as its weight. -/
theorem sum_coldCutPartial_sq_le (b : Box) (η : Torus b.side → ℝ) {K : ℝ}
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) (z : ℝ) (X : Configuration b) :
    (∑ p, coldCutPartial b η z p X ^ 2) ≤
      (z ^ 2 * K) * cutFieldSum b (fun x ↦ η x ^ 2) X *
        cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) X ^ 2 := by
  rw [Fintype.sum_prod_type]
  let c := cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) X
  calc
    _ = ∑ i, (z ^ 2 * η (X i) ^ 2 * c ^ 2) * (∑ j, coldProbePartial b.side η j (X i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ ↦ by dsimp only [coldCutPartial, c]; ring)
    _ ≤ ∑ i, (z ^ 2 * η (X i) ^ 2 * c ^ 2) * K :=
      Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hK (X i)) (by positivity))
    _ = _ := by
      unfold cutFieldSum
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      dsimp only [c]
      ring

end
end BoseEinstein
