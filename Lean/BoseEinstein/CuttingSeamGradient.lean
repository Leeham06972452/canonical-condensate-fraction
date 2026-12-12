import BoseEinstein.CuttingAssignedWaves
import BoseEinstein.CuttingKineticPartition
import BoseEinstein.CuttingSeamDifferentiability
import BoseEinstein.IdealAnnulusCellSymmetryNorms

/-!
# Kinetic energy of the seam cut

For each direction of the lifted configuration, a single one-body cutoff
varies. The derivative terms linear in the angle cancel when summing the
kinetic energies of the branches.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The seam angle pulled back by the coordinatewise quotient. -/
def liftedCuttingSeamAngle (L : SideLength) (w : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  cuttingSeamAngle L w (fun j ↦ (x j : AddCircle L.val))

/-- The one-coordinate derivative of the lifted seam angle. -/
def cuttingSeamCoordinateDerivative (L : SideLength) (w : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  (Real.pi / 2 * ∏ k ∈ Finset.univ.erase j, cuttingPeriodicFactor L w (x k)) *
    deriv (cuttingPeriodicFactor L w) (x j)

private theorem liftedCuttingSeamAngle_eq_prod (L : SideLength) (w : ℝ) (y : Fin 3 → ℝ) :
    liftedCuttingSeamAngle L w y = Real.pi / 2 * ∏ k, cuttingPeriodicFactor L w (y k) := rfl

set_option maxHeartbeats 570000 in
theorem hasDerivAt_liftedCuttingSeamAngle_coordinate (L : SideLength) {w : ℝ} (hw : 0 < w)
    (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ liftedCuttingSeamAngle L w (x + t • Pi.single j 1))
      (cuttingSeamCoordinateDerivative L w x j) 0 := by
  obtain ⟨_, _, hFac⟩ := exists_cuttingPeriodicFactor_hasDerivAt_bound
  let c := Real.pi / 2 * ∏ k ∈ Finset.univ.erase j, cuttingPeriodicFactor L w (x k)
  have hA : HasDerivAt (fun t : ℝ ↦ x j + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (x j)
  have hD : HasDerivAt (fun t : ℝ ↦ cuttingPeriodicFactor L w (x j + t))
      (deriv (cuttingPeriodicFactor L w) (x j)) 0 := by
    have h := (hFac L hw (x j + 0)).1.comp 0 hA
    change HasDerivAt (fun t : ℝ ↦ cuttingPeriodicFactor L w (x j + t)) _ 0 at h
    simpa only [add_zero, mul_one] using h
  have hEq (t : ℝ) : liftedCuttingSeamAngle L w (x + t • Pi.single j 1) =
      c * cuttingPeriodicFactor L w (x j + t) := by
    rw [liftedCuttingSeamAngle_eq_prod]
    rw [← Finset.prod_erase_mul _ _ (a := j) (Finset.mem_univ j)]
    have hE : (∏ k ∈ Finset.univ.erase j, cuttingPeriodicFactor L w ((x + t • Pi.single j (1 : ℝ) : Fin 3 → ℝ) k)) =
        ∏ k ∈ Finset.univ.erase j, cuttingPeriodicFactor L w (x k) := by
      apply Finset.prod_congr rfl
      intro k hk
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hE]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, c, mul_assoc]
  exact (hD.const_mul c).congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)

theorem exists_cuttingSeamCoordinateDerivative_bound :
    ∃ C > (0 : ℝ), ∀ L (w : ℝ), 0 < w → ∀ x j,
      |cuttingSeamCoordinateDerivative L w x j| ≤ C / w := by
  obtain ⟨C, hC, hD⟩ := exists_cuttingPeriodicFactor_deriv_bound
  refine ⟨(Real.pi / 2) * C, mul_pos Real.pi_div_two_pos hC, fun L w hw x j ↦ ?_⟩
  let f := cuttingPeriodicFactor L w
  have hf (k : Fin 3) : f (x k) ∈ Icc (0 : ℝ) 1 := cuttingInteriorFactor_mem_Icc _ _ _
  have hP₀ : 0 ≤ ∏ k ∈ Finset.univ.erase j, f (x k) := Finset.prod_nonneg (fun k _ ↦ (hf k).1)
  have hP₁ : ∏ k ∈ Finset.univ.erase j, f (x k) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ ↦ (hf k).1) (fun k _ ↦ (hf k).2)
  change |(Real.pi / 2 * ∏ k ∈ Finset.univ.erase j, f (x k)) * deriv f (x j)| ≤ _
  rw [abs_mul, abs_of_nonneg (mul_nonneg Real.pi_div_two_pos.le hP₀), mul_div_assoc]
  exact mul_le_mul (mul_le_of_le_one_right Real.pi_div_two_pos.le hP₁) (hD L hw (x j))
    (abs_nonneg _) Real.pi_div_two_pos.le

/-- The labelled output on lifted coordinates. -/
def cuttingLiftedAssignedWave (b : Box) (w : ℝ) (s : Fin b.particles → Bool)
    (ψ : LiftedConfiguration b → ℂ) (X : LiftedConfiguration b) : ℂ :=
  (∏ i, cuttingBranchFactor (liftedCuttingSeamAngle b.side w (X i)) (s i)) • ψ X

theorem contDiff_cuttingLiftedAssignedWave (b : Box) {w : ℝ} (hw : 0 < w)
    (s : Fin b.particles → Bool) {ψ : LiftedConfiguration b → ℂ}
    (hψ : ContDiff ℝ smoothOrder ψ) :
    ContDiff ℝ smoothOrder (cuttingLiftedAssignedWave b w s ψ) := by
  have hM : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦
      ∏ i, cuttingBranchFactor (liftedCuttingSeamAngle b.side w (X i)) (s i)) := by
    apply contDiff_prod
    intro i _
    let P : LiftedConfiguration b →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj i
    have hA : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ liftedCuttingSeamAngle b.side w (X i)) :=
      (contDiff_cuttingSeamAngle_periodic b.side hw).comp P.contDiff
    cases h : s i
    · exact (by simpa only [cuttingBranchFactor, h, Bool.false_eq_true, ite_false] using hA.cos)
    · exact (by simpa only [cuttingBranchFactor, h, ite_true] using hA.sin)
  exact hM.smul hψ

set_option maxHeartbeats 500000 in
/-- The total derivative norm in one direction is the original norm plus the
square of the cutoff derivative times the original density. -/
theorem sum_cuttingLiftedAssignedWave_fderiv_sq (b : Box) {w : ℝ} (hw : 0 < w)
    {ψ : LiftedConfiguration b → ℂ} (hψ : ContDiff ℝ smoothOrder ψ) (X : LiftedConfiguration b)
    (i : Fin b.particles) (j : Fin 3) :
    (∑ s : Fin b.particles → Bool,
      ‖fderiv ℝ (cuttingLiftedAssignedWave b w s ψ) X (cellDirection (i, j))‖ ^ 2) =
      ‖fderiv ℝ ψ X (cellDirection (i, j))‖ ^ 2 +
        cuttingSeamCoordinateDerivative b.side w (X i) j ^ 2 * ‖ψ X‖ ^ 2 := by
  let d := cellDirection (i, j)
  let g (t : ℝ) : LiftedConfiguration b := X + t • d
  let θ (k : Fin b.particles) := liftedCuttingSeamAngle b.side w (X k)
  let δ := cuttingSeamCoordinateDerivative b.side w (X i) j
  let ψ' := fderiv ℝ ψ X d
  let θi (t : ℝ) := liftedCuttingSeamAngle b.side w ((g t) i)
  have hg : HasDerivAt g d 0 := by
    simpa only [g, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add X
  have hg₀ : g 0 = X := by simp [g]
  have hOn (t : ℝ) : (g t) i = X i + t • Pi.single j 1 := by simp [g, d, cellDirection]
  have hOff (t : ℝ) (k : Fin b.particles) (hk : k ≠ i) : (g t) k = X k := by
    simp [g, d, cellDirection, Pi.single_eq_of_ne hk]
  have hθ : HasDerivAt θi δ 0 := by
    simpa only [θi, hOn, δ] using hasDerivAt_liftedCuttingSeamAngle_coordinate b.side hw (X i) j
  have hψ' : HasDerivAt (ψ ∘ g) ψ' 0 :=
    ((hψ.differentiable (by simp) X).hasFDerivAt.comp_hasDerivAt_of_eq 0 hg hg₀.symm)
  have hd (s : Fin b.particles → Bool) :
      fderiv ℝ (cuttingLiftedAssignedWave b w s ψ) X d =
        (∏ k ∈ Finset.univ.erase i, cuttingBranchFactor (θ k) (s k)) •
          cuttingBranchDerivative (θ i) δ (ψ X) ψ' (s i) := by
    let c := ∏ k ∈ Finset.univ.erase i, cuttingBranchFactor (θ k) (s k)
    let u (t : ℝ) := cuttingBranchFactor (θi t) (s i) • ψ (g t)
    have hEq : cuttingLiftedAssignedWave b w s ψ ∘ g = fun t ↦ c • u t := by
      ext t
      simp only [Function.comp_apply, cuttingLiftedAssignedWave, u]
      rw [← Finset.prod_erase_mul _ _ (a := i) (Finset.mem_univ i)]
      have hP : (∏ k ∈ Finset.univ.erase i, cuttingBranchFactor
          (liftedCuttingSeamAngle b.side w (g t k)) (s k)) = c := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [hOff t k (Finset.ne_of_mem_erase hk)]
      rw [hP, mul_smul]
    have hu : HasDerivAt u (cuttingBranchDerivative (θ i) δ (ψ X) ψ' (s i)) 0 := by
      obtain ⟨h₁, h₂, _⟩ := cutting_sin_cos_hasDerivAt hθ hψ'
      have hθ₀ : θi 0 = θ i := by simp only [θi, hg₀, θ]
      cases hs : s i
      · simpa only [u, cuttingBranchFactor, cuttingBranchDerivative, hs, Bool.false_eq_true,
          ite_false, hθ₀, Function.comp_apply, hg₀] using h₂
      · simpa only [u, cuttingBranchFactor, cuttingBranchDerivative, hs, ite_true, hθ₀,
          Function.comp_apply, hg₀] using h₁
    have hC := ((contDiff_cuttingLiftedAssignedWave b hw s hψ).differentiable (by simp) X).hasFDerivAt
    have h := (hC.comp_hasDerivAt_of_eq 0 hg hg₀.symm).deriv
    rw [hEq] at h
    exact h.symm.trans (hu.const_smul c).deriv
  change (∑ s : Fin b.particles → Bool, ‖fderiv ℝ (cuttingLiftedAssignedWave b w s ψ) X d‖ ^ 2) =
    ‖ψ'‖ ^ 2 + δ ^ 2 * ‖ψ X‖ ^ 2
  simp only [hd]
  exact sum_cuttingBranchDerivative_norm_sq θ i δ (ψ X) ψ'

/-- The cutoff adds at most a uniform inverse-width-squared correction for
each directional derivative. -/
theorem exists_cuttingLiftedAssignedWave_kinetic_bound :
    ∃ C > (0 : ℝ), ∀ (b : Box) (w : ℝ), 0 < w →
      ∀ {ψ : LiftedConfiguration b → ℂ}, ContDiff ℝ smoothOrder ψ → ∀ X,
      (∑ s : Fin b.particles → Bool, ∑ p : Direction b,
        ‖fderiv ℝ (cuttingLiftedAssignedWave b w s ψ) X (cellDirection p)‖ ^ 2) ≤
        (∑ p : Direction b, ‖fderiv ℝ ψ X (cellDirection p)‖ ^ 2) +
          C * b.particles / w ^ 2 * ‖ψ X‖ ^ 2 := by
  obtain ⟨C, hC, hD⟩ := exists_cuttingSeamCoordinateDerivative_bound
  refine ⟨3 * C ^ 2, by positivity, fun b w hw ψ hψ X ↦ ?_⟩
  rw [Finset.sum_comm]
  have h (p : Direction b) := sum_cuttingLiftedAssignedWave_fderiv_sq b hw hψ X p.1 p.2
  simp_rw [h, Prod.mk.eta, Finset.sum_add_distrib]
  apply add_le_add_right
  calc
    _ ≤ ∑ _ : Direction b, (C / w) ^ 2 * ‖ψ X‖ ^ 2 :=
      Finset.sum_le_sum (fun p _ ↦ mul_le_mul_of_nonneg_right
        (by nlinarith [hD b.side w hw (X p.1) p.2, le_abs_self (cuttingSeamCoordinateDerivative b.side w (X p.1) p.2),
          neg_abs_le (cuttingSeamCoordinateDerivative b.side w (X p.1) p.2), div_nonneg hC.le hw.le]) (sq_nonneg _))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat, div_pow]
      ring

end
end BoseEinstein
