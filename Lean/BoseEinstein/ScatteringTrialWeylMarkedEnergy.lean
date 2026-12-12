import BoseEinstein.ScatteringTrialWeylKineticColumns
import BoseEinstein.ScatteringTrialSmoothPeriodicProfile
import BoseEinstein.ScatteringTrialKineticAssemblyIMS

/-!
# Physical torus energy and its marked majorants

The Cartesian derivative in the physical form equals the Euclidean
particle gradient in the marked energy estimate. Both the kernels and
the remaining Jastrow product depend only on the torus positions.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators
open private sum_sq_apply_dual from BoseEinstein.ScatteringTrialKineticAssemblyIMS

noncomputable section

variable {L : SideLength}

/-- The periodized pair potential, with zero soft energy in the hard-core case. -/
def Interaction.scatteringTrialPairPotential (v : Interaction) (L : SideLength) (x : Torus L) : ℝ :=
  match v with
  | .bounded w => w.periodize L x
  | .hardSphere _ => 0

theorem Interaction.scatteringTrialPairPotential_nonneg (v : Interaction) (L : SideLength) (x : Torus L) :
    0 ≤ v.scatteringTrialPairPotential L x := by
  cases v with
  | bounded w => exact w.periodize_nonneg L x
  | hardSphere _ => exact le_rfl

theorem Interaction.measurable_scatteringTrialPairPotential (v : Interaction) (L : SideLength) :
    Measurable (v.scatteringTrialPairPotential L) := by
  cases v with
  | bounded w => exact w.measurable_periodize L
  | hardSphere _ => exact measurable_const

theorem Interaction.scatteringTrialPairPotential_even_of_fits (v : Interaction) (L : SideLength)
    (hFits : ∀ w, v = .bounded w → w.range < L.val / 2) (x : Torus L) :
    v.scatteringTrialPairPotential L (-x) = v.scatteringTrialPairPotential L x := by
  cases v with
  | hardSphere _ => rfl
  | bounded w =>
    change w.periodize L (-x) = w.periodize L x
    rw [w.periodize_eq_radial_torusDistance L (hFits w rfl), w.periodize_eq_radial_torusDistance L (hFits w rfl)]
    exact scatteringTrialPeriodicPair_even L w.radialValue x

private theorem scatteringTrialPairPotential_eq_pairEnergy (v : Interaction) (L : SideLength)
    (n : ℕ) (X : Configuration ⟨n, L⟩) :
    (∑ p ∈ scatteringTrialPairs (Fin n), v.scatteringTrialPairPotential L (X p.1 - X p.2)) =
      v.pairEnergy ⟨n, L⟩ X := by
  cases v with
  | hardSphere _ => simp [Interaction.scatteringTrialPairPotential, Interaction.pairEnergy]
  | bounded w =>
    simp only [scatteringTrialPairs, Interaction.scatteringTrialPairPotential, Interaction.pairEnergy,
      Finset.sum_filter, Fintype.sum_prod_type]

private def euclideanPairLift (f : ScatteringTrialProfile L) (x : Position) : ℝ :=
  f.value (projectScatteringDisplacement L (WithLp.ofLp x))

private theorem euclideanPairLift_contDiff (f : ScatteringTrialProfile L) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (euclideanPairLift f) :=
  f.smooth.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff

private theorem projectScatteringDisplacement_sub (L : SideLength) (x y : Position) :
    projectScatteringDisplacement L (WithLp.ofLp (x - y)) =
      projectScatteringDisplacement L (WithLp.ofLp x) - projectScatteringDisplacement L (WithLp.ofLp y) := by
  funext j
  change ((x j - y j : ℝ) : AddCircle L.val) = (x j : AddCircle L.val) - (y j : AddCircle L.val)
  exact AddCircle.coe_sub L.val (x j) (y j)

private theorem projectScatteringDisplacement_neg (L : SideLength) (x : Position) :
    projectScatteringDisplacement L (WithLp.ofLp (-x)) = -projectScatteringDisplacement L (WithLp.ofLp x) := by
  funext j
  change ((-x j : ℝ) : AddCircle L.val) = -(x j : AddCircle L.val)
  exact AddCircle.coe_neg L.val

private theorem deletedFactor_euclideanPairLift (f : ScatteringTrialProfile L) {n : ℕ}
    (Y : Fin n → Position) (S : Finset (Fin n)) :
    scatteringTrialDeletedFactor (euclideanPairLift f) Y S =
      scatteringTrialDeletedFactor f.value (fun i ↦ projectScatteringDisplacement L (WithLp.ofLp (Y i))) S := by
  unfold scatteringTrialDeletedFactor euclideanPairLift
  simp only [projectScatteringDisplacement_sub]

/-- The norm of the physical pair derivative with the torus displacement
as the center of its Euclidean chart. -/
def ScatteringTrialProfile.pairGradient (f : ScatteringTrialProfile L) (x : Torus L) : ℝ :=
  ‖fderiv ℝ (fun y : Position ↦ f.value (torusProjectLocalPosition L x y)) 0‖

private theorem pairGradient_projectScatteringDisplacement (f : ScatteringTrialProfile L) (y : Position) :
    f.pairGradient (projectScatteringDisplacement L (WithLp.ofLp y)) = ‖fderiv ℝ (euclideanPairLift f) y‖ := by
  let x := projectScatteringDisplacement L (WithLp.ofLp y)
  have hEq (z : Position) : f.value (torusProjectLocalPosition L x z) = euclideanPairLift f (z + y) := by
    apply congrArg f.value
    funext j
    change (z j : AddCircle L.val) + (y j : AddCircle L.val) = ((z j + y j : ℝ) : AddCircle L.val)
    exact (AddCircle.coe_add L.val (z j) (y j)).symm
  have hD := (euclideanPairLift_contDiff f).differentiable (by simp) y
  have hAdd : HasFDerivAt (fun z : Position ↦ z + y) (ContinuousLinearMap.id ℝ Position) 0 :=
    (hasFDerivAt_id 0).add_const y
  have hAt : HasFDerivAt (euclideanPairLift f) (fderiv ℝ (euclideanPairLift f) y) (0 + y) := by
    simpa only [zero_add] using hD.hasFDerivAt
  rw [ScatteringTrialProfile.pairGradient, show (fun z : Position ↦ f.value (torusProjectLocalPosition L x z)) = _ from
    funext hEq]
  have hDeriv : fderiv ℝ (fun z : Position ↦ euclideanPairLift f (z + y)) 0 = fderiv ℝ (euclideanPairLift f) y := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using (hAt.comp 0 hAdd).fderiv
  rw [hDeriv]

private theorem measurable_quotient_lift (L : SideLength) :
    Measurable (fun x : Torus L ↦ WithLp.toLp 2 (fun j ↦ liftedCoordinate L (x j)) : Torus L → Position) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.measurable.comp
    (Measurable.of_eval fun j ↦ (measurable_liftedCoordinate L).comp (measurable_pi_apply j))

private theorem projectScatteringDisplacement_quotient_lift (L : SideLength) (x : Torus L) :
    projectScatteringDisplacement L (fun j ↦ liftedCoordinate L (x j)) = x := by
  funext j
  simp [projectScatteringDisplacement, liftedCoordinate]

theorem ScatteringTrialProfile.measurable_value (f : ScatteringTrialProfile L) : Measurable f.value := by
  have h := (euclideanPairLift_contDiff f).continuous.measurable.comp (measurable_quotient_lift L)
  simpa only [Function.comp_def, euclideanPairLift, WithLp.ofLp_toLp,
    projectScatteringDisplacement_quotient_lift] using h

theorem ScatteringTrialProfile.measurable_pairGradient (f : ScatteringTrialProfile L) : Measurable f.pairGradient := by
  have h := ((euclideanPairLift_contDiff f).continuous_fderiv (by simp)).norm.measurable.comp (measurable_quotient_lift L)
  simp only [Function.comp_def, ← pairGradient_projectScatteringDisplacement f,
    projectScatteringDisplacement_quotient_lift] at h
  exact h

private def particleCartesianInjection (n : ℕ) (i : Fin n) : Position →L[ℝ] LiftedConfiguration ⟨n, L⟩ :=
  ContinuousLinearMap.pi (fun j ↦ if i = j then
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap else 0)

set_option maxHeartbeats 1100000 in
private theorem factorPartial_euclideanPairLift (f : ScatteringTrialProfile L) (n : ℕ)
    (X : Configuration ⟨n, L⟩) (i : Fin n) (j : Fin 3) :
    let Y (k : Fin n) : Position := WithLp.toLp 2 (liftConfiguration ⟨n, L⟩ X k)
    f.factorPartial n (i, j) X =
      fderiv ℝ (fun y ↦ scatteringTrialFactor (euclideanPairLift f) (Function.update Y i y)) (Y i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  intro Y
  classical
  let C := liftConfiguration ⟨n, L⟩ X
  let P : Position →L[ℝ] LiftedConfiguration ⟨n, L⟩ := particleCartesianInjection (L := L) n i
  let T (y : Position) := C + P (y - Y i)
  let G (Z : LiftedConfiguration ⟨n, L⟩) := f.factor n (projectConfiguration ⟨n, L⟩ Z)
  have hT : HasFDerivAt T P (Y i) := by
    simpa only [T, ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
      (P.hasFDerivAt.comp (Y i) ((hasFDerivAt_id (Y i)).sub_const (Y i))).const_add C
  have hTC : T (Y i) = C := by simp [T]
  have hG : HasFDerivAt G (fderiv ℝ G C) (T (Y i)) := by
    rw [hTC]
    exact ((f.factor_contDiff_real n).differentiable (by simp) C).hasFDerivAt
  have hP (y : Position) (k : Fin n) (l : Fin 3) : P y k l = if i = k then y l else 0 := by
    change ((if i = k then (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
      else 0) y) l = _
    split <;> rfl
  have hEq (y : Position) : scatteringTrialFactor (euclideanPairLift f) (Function.update Y i y) = G (T y) := by
    rw [scatteringTrialFactor, deletedFactor_euclideanPairLift]
    change scatteringTrialDeletedFactor f.value _ ∅ = scatteringTrialDeletedFactor f.value _ ∅
    congr 1
    funext k l
    change (Function.update Y i y k l : AddCircle L.val) = ((C k l + P (y - Y i) k l : ℝ) : AddCircle L.val)
    rw [hP]
    by_cases hk : i = k
    · subst k
      rw [Function.update_self, ite_eq_left rfl]
      apply congrArg (fun t : ℝ ↦ (t : AddCircle L.val))
      change y l = C i l + (y l - Y i l)
      change y l = C i l + (y l - C i l)
      ring
    · rw [Function.update_of_ne (Ne.symm hk), ite_eq_right hk, add_zero]
  have hBasis : P (EuclideanSpace.basisFun (Fin 3) ℝ j) = Pi.single i (Pi.single j 1) := by
    funext k l
    rw [hP]
    by_cases hk : k = i
    · subst k
      by_cases hl : l = j
      · subst l
        simp [EuclideanSpace.basisFun_apply]
      · simp [EuclideanSpace.basisFun_apply, hl, Pi.single, Function.update_of_ne]
    · simp [hk, Ne.symm hk, Pi.single, Function.update_of_ne]
  change fderiv ℝ G C (Pi.single i (Pi.single j 1)) = _
  rw [funext hEq]
  change fderiv ℝ G C (Pi.single i (Pi.single j 1)) = fderiv ℝ (G ∘ T) (Y i) _
  rw [(hG.comp (Y i) hT).fderiv, ContinuousLinearMap.comp_apply, hBasis]

private theorem gradientCost_eq_euclideanPairLift (f : ScatteringTrialProfile L) (n : ℕ)
    (X : Configuration ⟨n, L⟩) :
    let Y (k : Fin n) : Position := WithLp.toLp 2 (liftConfiguration ⟨n, L⟩ X k)
    f.gradientCost n X = ∑ i, scatteringTrialParticleGradient (euclideanPairLift f) Y i ^ 2 := by
  intro Y
  rw [ScatteringTrialProfile.gradientCost, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [factorPartial_euclideanPairLift f n X i]
  exact sum_sq_apply_dual (EuclideanSpace.basisFun (Fin 3) ℝ) _

/-- The ordered pair majorant on the physical position sector. -/
def ScatteringTrialProfile.markedPairCost (f : ScatteringTrialProfile L) (v : Interaction) (c : ℝ)
    (n : ℕ) (X : Configuration ⟨n, L⟩) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i,
    (c * f.pairGradient (X i - X j) ^ 2 + v.scatteringTrialPairPotential L (X i - X j) / 2 * f.value (X i - X j) ^ 2) *
      scatteringTrialDeletedFactor f.value X {i, j} ^ 2

/-- The ordered triple majorant on the physical position sector. -/
def ScatteringTrialProfile.markedTripleCost (f : ScatteringTrialProfile L)
    (n : ℕ) (X : Configuration ⟨n, L⟩) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
    f.pairGradient (X i - X j) * f.pairGradient (X i - X k) * scatteringTrialDeletedFactor f.value X {i, j, k} ^ 2

theorem ScatteringTrialProfile.markedPairCost_nonneg (f : ScatteringTrialProfile L) (v : Interaction) {c : ℝ}
    (hc : 0 ≤ c) (n : ℕ) (X : Configuration ⟨n, L⟩) : 0 ≤ f.markedPairCost v c n X :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg hc (sq_nonneg _)) (mul_nonneg
      (div_nonneg (v.scatteringTrialPairPotential_nonneg L (X i - X j)) (by norm_num)) (sq_nonneg _))) (sq_nonneg _)

theorem ScatteringTrialProfile.markedTripleCost_nonneg (f : ScatteringTrialProfile L) (n : ℕ)
    (X : Configuration ⟨n, L⟩) : 0 ≤ f.markedTripleCost n X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)

private theorem ScatteringTrialProfile.measurable_deletedFactor (f : ScatteringTrialProfile L) (n : ℕ)
    (S : Finset (Fin n)) : Measurable (fun X : Configuration ⟨n, L⟩ ↦ scatteringTrialDeletedFactor f.value X S) := by
  unfold scatteringTrialDeletedFactor
  exact Finset.measurable_prod _ (fun p _ ↦ f.measurable_value.comp ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2)))

theorem ScatteringTrialProfile.measurable_markedPairCost (f : ScatteringTrialProfile L) (v : Interaction) (c : ℝ)
    (n : ℕ) : Measurable (f.markedPairCost v c n) := by
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  let T (X : Configuration ⟨n, L⟩) := X i - X j
  have hT : Measurable T := (measurable_pi_apply i).sub (measurable_pi_apply j)
  exact (((f.measurable_pairGradient.comp hT).pow_const 2 |>.const_mul c).add
    (((v.measurable_scatteringTrialPairPotential L).comp hT).div_const 2 |>.mul
      ((f.measurable_value.comp hT).pow_const 2))).mul ((f.measurable_deletedFactor n {i, j}).pow_const 2)

theorem ScatteringTrialProfile.measurable_markedTripleCost (f : ScatteringTrialProfile L) (n : ℕ) :
    Measurable (f.markedTripleCost n) := by
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro k _
  exact ((f.measurable_pairGradient.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).mul
    (f.measurable_pairGradient.comp ((measurable_pi_apply i).sub (measurable_pi_apply k)))).mul
      ((f.measurable_deletedFactor n {i, j, k}).pow_const 2)

set_option maxHeartbeats 1200000 in
/-- The actual physical energy density is bounded by its marked pair and
triple sums with the full Jastrow factor on the unmarked particles. -/
theorem ScatteringTrialProfile.localEnergyCost_le_marked (f : ScatteringTrialProfile L) (v : Interaction) {c : ℝ}
    (hc : 0 ≤ c) (hvEven : ∀ x, v.scatteringTrialPairPotential L (-x) = v.scatteringTrialPairPotential L x)
    (n : ℕ) (X : Configuration ⟨n, L⟩) :
    f.localEnergyCost v c n X ≤ f.markedPairCost v c n X + c * f.markedTripleCost n X := by
  let Y (k : Fin n) : Position := WithLp.toLp 2 (liftConfiguration ⟨n, L⟩ X k)
  let V (y : Position) := v.scatteringTrialPairPotential L (projectScatteringDisplacement L (WithLp.ofLp y))
  have hY (k : Fin n) : projectScatteringDisplacement L (WithLp.ofLp (Y k)) = X k :=
    congrFun (project_liftConfiguration ⟨n, L⟩ X) k
  have hDiff (i j : Fin n) (_ : j ≠ i) : DifferentiableAt ℝ (euclideanPairLift f) (Y i - Y j) :=
    (euclideanPairLift_contDiff f).differentiable (by simp) _
  have h := scatteringTrialEnergy_le (f := euclideanPairLift f) (v := V) hc (fun _ ↦ f.range _)
    (fun y ↦ by rw [euclideanPairLift, projectScatteringDisplacement_neg]; exact f.even _)
    (fun _ ↦ v.scatteringTrialPairPotential_nonneg L _)
    (fun y ↦ by dsimp only [V]; rw [projectScatteringDisplacement_neg]; exact hvEven _) Y hDiff
  dsimp only at h
  simp_rw [← pairGradient_projectScatteringDisplacement f, projectScatteringDisplacement_sub, hY,
    deletedFactor_euclideanPairLift f, hY] at h
  have hV (i j : Fin n) : V (Y i - Y j) = v.scatteringTrialPairPotential L (X i - X j) := by
    dsimp only [V]
    rw [projectScatteringDisplacement_sub, hY, hY]
  have hF (i j : Fin n) : euclideanPairLift f (Y i - Y j) = f.value (X i - X j) := by
    rw [euclideanPairLift, projectScatteringDisplacement_sub, hY, hY]
  simp_rw [hV, hF, scatteringTrialPairPotential_eq_pairEnergy v L n X] at h
  have hFactor : scatteringTrialFactor (euclideanPairLift f) Y = f.factor n X := by
    rw [ScatteringTrialProfile.factor, scatteringTrialFactor, scatteringTrialFactor, deletedFactor_euclideanPairLift f]
    simp only [hY]
  rw [ScatteringTrialProfile.localEnergyCost, gradientCost_eq_euclideanPairLift f n X, ← hFactor]
  exact h

end
end BoseEinstein
