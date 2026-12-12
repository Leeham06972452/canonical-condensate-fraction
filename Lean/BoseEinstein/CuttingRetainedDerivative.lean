import BoseEinstein.CuttingProductWave

/-!
# Derivatives in the retained factor

Differentiating a retained slice in one coordinate equals differentiating
the original cut branch in that label's coordinate.
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

theorem splitCut_symm_apply {P : Type*} [MeasurableSpace P] {N n m : ℕ}
    (e : Fin N ≃ Fin n ⊕ Fin m) (X : Fin n → P) (Y : Fin m → P) (i : Fin N) :
    ((splitPi e.symm).symm (X, Y)) i = (e i).elim X Y := by
  let Z := (splitPi e.symm).symm (X, Y)
  have hZ : splitPi e.symm Z = (X, Y) := (splitPi e.symm).apply_symm_apply _
  rcases hi : e i with k | k
  · have h := congrArg (fun a : (Fin n → P) × (Fin m → P) ↦ a.1 k) hZ
    change (splitPi e.symm Z).1 k = X k at h
    rw [splitPi_fst_apply, e.symm_apply_eq.2 hi.symm] at h
    exact h
  · have h := congrArg (fun a : (Fin n → P) × (Fin m → P) ↦ a.2 k) hZ
    change (splitPi e.symm Z).2 k = Y k at h
    rw [splitPi_snd_apply, e.symm_apply_eq.2 hi.symm] at h
    exact h

theorem project_mergeCutCoordinates (b : Box) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m)
    (X : LiftedConfiguration ⟨n, b.side⟩) (Y : LiftedConfiguration ⟨m, b.side⟩) :
    projectConfiguration b (mergeCutCoordinates e X Y) =
      (splitPi e.symm).symm (projectConfiguration ⟨n, b.side⟩ X, projectConfiguration ⟨m, b.side⟩ Y) := by
  funext i j
  rw [splitCut_symm_apply]
  rcases hi : e i with k | k <;> simp only [mergeCutCoordinates, projectConfiguration, hi, Sum.elim_inl, Sum.elim_inr]

theorem lift_splitCut_symm (b : Box) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) (X : Configuration ⟨n, b.side⟩) (Y : Configuration ⟨m, b.side⟩) :
    liftConfiguration b ((splitPi e.symm).symm (X, Y)) =
      mergeCutCoordinates e (liftConfiguration ⟨n, b.side⟩ X) (liftConfiguration ⟨m, b.side⟩ Y) := by
  funext i j
  simp only [liftConfiguration, splitCut_symm_apply, mergeCutCoordinates]
  rcases hi : e i with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr, liftConfiguration]

theorem mergeCutCoordinates_add_direction_left {N n m : ℕ} (e : Fin N ≃ Fin n ⊕ Fin m)
    (X : Fin n → Fin 3 → ℝ) (Y : Fin m → Fin 3 → ℝ) (p : Fin n × Fin 3) (t : ℝ) :
    mergeCutCoordinates e (X + t • cellDirection p) Y =
      mergeCutCoordinates e X Y + t • cellDirection (e.symm (Sum.inl p.1), p.2) := by
  funext i
  rcases hi : e i with k | k
  · have he : i = e.symm (Sum.inl k) := e.eq_symm_apply.2 hi
    simp only [mergeCutCoordinates, hi, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, cellDirection]
    by_cases hk : k = p.1
    · simp only [hk, he, Pi.single_eq_same]
    · have hne : i ≠ e.symm (Sum.inl p.1) := fun h ↦ hk (Sum.inl.inj (by
        simpa only [hi, Equiv.apply_symm_apply] using congrArg e h))
      simp only [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hne]
  · have hne : i ≠ e.symm (Sum.inl p.1) := fun h ↦ Sum.inr_ne_inl (by
      simpa only [hi, Equiv.apply_symm_apply] using congrArg e h)
    simp only [mergeCutCoordinates, hi, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, cellDirection,
      Pi.single_eq_of_ne hne, smul_zero, add_zero]

theorem fderiv_apply_eq_deriv_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {X : E} (hf : DifferentiableAt ℝ f X) (d : E) :
    fderiv ℝ f X d = deriv (fun t : ℝ ↦ f (X + t • d)) 0 := by
  have hL : HasDerivAt (fun t : ℝ ↦ X + t • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add X
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)).deriv.symm

theorem coordinateDerivative_cuttingRetainedSmoothTest (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (X : Configuration ⟨n, b.side⟩) (Y : Configuration ⟨m, b.side⟩) (p : Direction ⟨n, b.side⟩) :
    coordinateDerivative ⟨n, b.side⟩
      (cuttingRetainedSmoothTest b v e hw f (liftConfiguration ⟨m, b.side⟩ Y)).toFun p X =
      coordinateDerivative b (cuttingSmoothTest b v hw f (cuttingAssignment e)).toFun
        (e.symm (Sum.inl p.1), p.2) ((splitPi e.symm).symm (X, Y)) := by
  let A : Box := ⟨n, b.side⟩
  let D : Box := ⟨m, b.side⟩
  let g := cuttingRetainedSmoothTest b v e hw f (liftConfiguration D Y)
  let c := cuttingSmoothTest b v hw f (cuttingAssignment e)
  let X' := liftConfiguration A X
  let Y' := liftConfiguration D Y
  let Z := (splitPi e.symm).symm (X, Y)
  let d := cellDirection (e.symm (Sum.inl p.1), p.2)
  have hEq (U : LiftedConfiguration A) :
      g.toFun (projectConfiguration A U) = c.toFun (projectConfiguration b (mergeCutCoordinates e U Y')) := by
    rw [project_mergeCutCoordinates b e U Y', show projectConfiguration D Y' = Y from project_liftConfiguration D Y]
    exact (cuttingProductWave_left_slice b v e hw f (projectConfiguration A U) Y).symm
  have hMove (t : ℝ) : mergeCutCoordinates e (X' + t • cellDirection p) Y' = liftConfiguration b Z + t • d := by
    rw [mergeCutCoordinates_add_direction_left]
    exact congrArg (fun a : LiftedConfiguration b ↦ a + t • d) (lift_splitCut_symm b e X Y).symm
  change fderiv ℝ (fun U : LiftedConfiguration A ↦ g.toFun (projectConfiguration A U)) X' (cellDirection p) =
    fderiv ℝ (fun U : LiftedConfiguration b ↦ c.toFun (projectConfiguration b U)) (liftConfiguration b Z) d
  rw [fderiv_apply_eq_deriv_line ((g.smooth.differentiable (by simp)) X'),
    fderiv_apply_eq_deriv_line ((c.smooth.differentiable (by simp)) (liftConfiguration b Z))]
  congr 1
  funext t
  rw [hEq, hMove]

end
end BoseEinstein
