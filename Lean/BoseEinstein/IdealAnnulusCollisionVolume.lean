import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Volumes of collision neighborhoods in a bounded cell

A pair of particles can be close only in a set whose volume is cubic in
their separation cutoff. The estimate uses the position of one of the
particles as a separate three-dimensional integration variable.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

private def splitFinitePosition {ι : Type*} [DecidableEq ι] (i : ι) :
    (ι → Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) × ({k : ι // k ≠ i} → Fin 3 → ℝ) where
  toEquiv := Equiv.funSplitAt i (Fin 3 → ℝ)
  measurable_toFun := (measurable_pi_apply i).prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst j
      simpa only [Equiv.funSplitAt_symm_apply, dite_true] using measurable_fst
    · simpa only [Equiv.funSplitAt_symm_apply, dite_eq_right hj, Function.comp_def] using
        (measurable_pi_apply (⟨j, hj⟩ : {k : ι // k ≠ i})).comp measurable_snd

private theorem measurePreserving_splitFinitePosition {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    MeasurePreserving (splitFinitePosition i) volume
      ((volume : Measure (Fin 3 → ℝ)).prod (volume : Measure ({k : ι // k ≠ i} → Fin 3 → ℝ))) := by
  let _ : Unique {k : ι // k = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun j ↦ Subtype.ext j.property⟩
  let _ : Fintype {k : ι // k = i} := Subtype.fintype (· = i)
  let μ : Measure (Fin 3 → ℝ) := volume
  let ν : Measure ({k : ι // k ≠ i} → Fin 3 → ℝ) := Measure.pi (fun _ ↦ μ)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ Fin 3 → ℝ) (· = i)
  have he : MeasurePreserving e (Measure.pi (fun _ : ι ↦ μ))
      ((Measure.pi (fun _ : {k : ι // k = i} ↦ μ)).prod ν) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ μ) (· = i)
  have h := (measurePreserving_funUnique μ {k : ι // k = i}).prod (MeasurePreserving.id ν)
  have hP : (Measure.pi (fun _ : {k : ι // k = i} ↦ μ)) =
      @Measure.pi {k : ι // k = i} (fun _ ↦ Fin 3 → ℝ) Unique.fintype _ (fun _ ↦ μ) :=
    congrArg (fun F ↦ @Measure.pi {k : ι // k = i} (fun _ ↦ Fin 3 → ℝ) F _ (fun _ ↦ μ))
      (Subsingleton.elim _ _)
  rw [hP] at he
  exact h.comp he

private theorem volume_positionCube (x : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal ((2 * r) ^ 3) := by
  rw [closedBall_pi x hr, volume_pi_pi]
  simp only [Real.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hr)]

/-- The configurations in a bounded cube with one pair within distance
`r` in the coordinate sup norm have volume at most the volume of a
three-dimensional cube of radius `r` times the volume of the remaining
configuration cube. -/
theorem volume_pairCollisionTube_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (hij : j ≠ i) (S : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume {X : ι → Fin 3 → ℝ | ‖X‖ ≤ S ∧ ‖X i - X j‖ ≤ r} ≤
      ENNReal.ofReal ((2 * r) ^ 3) *
        volume (Metric.closedBall (0 : {k : ι // k ≠ i} → Fin 3 → ℝ) S) := by
  let X := ι → Fin 3 → ℝ
  let B := {k : ι // k ≠ i} → Fin 3 → ℝ
  let C : Set B := Metric.closedBall 0 S
  let U : Set X := {x | ‖x‖ ≤ S ∧ ‖x i - x j‖ ≤ r}
  let e := splitFinitePosition i
  let p : {k : ι // k ≠ i} := ⟨j, hij⟩
  let w := ENNReal.ofReal ((2 * r) ^ 3)
  have hU : MeasurableSet U :=
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le ((continuous_apply i).sub (continuous_apply j)).norm continuous_const)).measurableSet
  have hE : MeasurePreserving e.symm ((volume : Measure (Fin 3 → ℝ)).prod (volume : Measure B)) volume :=
    (measurePreserving_splitFinitePosition i).symm
  change volume U ≤ w * volume C
  rw [← hE.measure_preimage hU.nullMeasurableSet,
    Measure.prod_apply_symm (e.symm.measurable hU)]
  calc
    _ ≤ ∫⁻ Y : B, C.indicator (fun _ ↦ w) Y := by
      apply lintegral_mono
      intro Y
      let A : Set (Fin 3 → ℝ) := (fun x ↦ (x, Y)) ⁻¹' (e.symm ⁻¹' U)
      have hx (x : Fin 3 → ℝ) : (e.symm (x, Y)) i = x := by
        change (Equiv.funSplitAt i (Fin 3 → ℝ)).symm (x, Y) i = x
        simp only [Equiv.funSplitAt_symm_apply, dite_true]
      have hy (x : Fin 3 → ℝ) (k : {k : ι // k ≠ i}) :
          (e.symm (x, Y)) k.val = Y k := by
        change (Equiv.funSplitAt i (Fin 3 → ℝ)).symm (x, Y) k.val = Y k
        simp only [Equiv.funSplitAt_symm_apply, dite_eq_right k.property]
      change volume A ≤ _
      by_cases hY : Y ∈ C
      · rw [indicator_of_mem hY]
        have hsub : A ⊆ Metric.closedBall (Y p) r := by
          intro x hxA
          have hx' : ‖e.symm (x, Y) i - e.symm (x, Y) p.val‖ ≤ r := hxA.2
          rw [hx x, hy x p] at hx'
          exact Metric.mem_closedBall.2 (by rwa [dist_eq_norm])
        exact (measure_mono hsub).trans_eq (volume_positionCube (Y p) hr)
      · rw [indicator_of_notMem hY]
        have he : A = ∅ := by
          refine eq_empty_iff_forall_notMem.2 fun x hxA ↦ hY ?_
          change ‖e.symm (x, Y)‖ ≤ S ∧ ‖e.symm (x, Y) i - e.symm (x, Y) j‖ ≤ r at hxA
          apply Metric.mem_closedBall.2
          rw [dist_zero_right]
          exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hxA.1)).2 fun k ↦ by
            rw [← hy x k]
            exact (norm_le_pi_norm _ k.val).trans hxA.1
        rw [he, measure_empty]
    _ = _ := lintegral_indicator_const Metric.isClosed_closedBall.measurableSet w

/-- The part of a configuration cube where at least one distinct pair is
within the specified coordinate distance. -/
def collisionNeighborhood {ι : Type*} [Fintype ι] (S r : ℝ) : Set (ι → Fin 3 → ℝ) :=
  {X | ‖X‖ ≤ S ∧ ∃ i j, i ≠ j ∧ ‖X i - X j‖ ≤ r}

private theorem collisionNeighborhood_eq_iUnion {ι : Type*} [Fintype ι] (S r : ℝ) :
    collisionNeighborhood (ι := ι) S r = ⋃ p : {q : ι × ι // q.1 ≠ q.2},
      {X : ι → Fin 3 → ℝ | ‖X‖ ≤ S ∧ ‖X p.val.1 - X p.val.2‖ ≤ r} := by
  ext X
  constructor
  · rintro ⟨hS, i, j, hij, hr⟩
    exact mem_iUnion.2 ⟨⟨(i, j), hij⟩, hS, hr⟩
  · intro h
    rcases mem_iUnion.1 h with ⟨⟨⟨i, j⟩, hij⟩, hS, hr⟩
    exact ⟨hS, i, j, hij, hr⟩

theorem isClosed_collisionNeighborhood {ι : Type*} [Fintype ι] (S r : ℝ) :
    IsClosed (collisionNeighborhood (ι := ι) S r) := by
  classical
  rw [collisionNeighborhood_eq_iUnion]
  refine isClosed_iUnion_of_finite (fun p ↦ ?_)
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le ((continuous_apply p.val.1).sub (continuous_apply p.val.2)).norm continuous_const)

/-- With a fixed cell and finitely many particles, the volume of the
union of close-pair tubes is bounded by a constant times the cubed radius. -/
theorem volume_collisionNeighborhood_le {ι : Type*} [Fintype ι] (S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ (0 : ℝ),
      volume (collisionNeighborhood (ι := ι) S r) ≤ ENNReal.ofReal (C * r ^ 3) := by
  classical
  let P := {q : ι × ι // q.1 ≠ q.2}
  let V (p : P) := volume (Metric.closedBall (0 : {k : ι // k ≠ p.val.1} → Fin 3 → ℝ) S)
  have hV (p : P) : V p ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  let C := 8 * ∑ p : P, (V p).toReal
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  rw [collisionNeighborhood_eq_iUnion]
  calc
    _ ≤ ∑' p : P, volume {X : ι → Fin 3 → ℝ | ‖X‖ ≤ S ∧ ‖X p.val.1 - X p.val.2‖ ≤ r} :=
      measure_iUnion_le _
    _ ≤ ∑' p : P, ENNReal.ofReal ((2 * r) ^ 3) * V p := ENNReal.tsum_le_tsum fun p ↦
      volume_pairCollisionTube_le p.val.1 p.val.2 (Ne.symm p.property) S hr
    _ = _ := by
      rw [tsum_fintype, ← Finset.mul_sum]
      have hsum : (∑ p : P, V p) = ENNReal.ofReal (∑ p : P, (V p).toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
        exact Finset.sum_congr rfl (fun p _ ↦ (ENNReal.ofReal_toReal (hV p)).symm)
      rw [hsum, ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (by norm_num) hr) 3)]
      congr 1
      dsimp only [C]
      ring

end
end BoseEinstein
