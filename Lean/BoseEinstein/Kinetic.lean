import BoseEinstein.Fourier

/-!
# Free kinetic energy of Fourier modes

The derivative is computed in the physical torus coordinates. For a
labelled product wave the squared gradient norm is the sum of the
one-particle eigenvalues \(|2\pi k_i/L|^2\).
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

/-- The eigenvalue of the free \(N\)-particle Hamiltonian at a given occupation. -/
def occupationKineticEnergy {N : ℕ} (L : SideLength) (n : Occupation N) : ℝ :=
  (n.counts.toMultiset.map (fun k ↦ momentumNorm L k ^ 2)).sum

theorem occupationKineticEnergy_assignment {N : ℕ} (L : SideLength) (k : ModeAssignment N) :
    occupationKineticEnergy L (assignmentOccupation k) = ∑ i : Fin N, momentumNorm L (k i) ^ 2 := by
  simp only [occupationKineticEnergy, assignmentOccupation, Multiset.toFinsupp_toMultiset,
    ← Fin.univ_val_map, Multiset.map_map]
  rfl

/-- The multiplier for one Cartesian derivative of a product Fourier mode. -/
def kineticFactor (b : Box) (k : ModeAssignment b.particles) (p : Direction b) : ℂ :=
  ((2 * Real.pi / b.side.val * (k p.1 p.2 : ℝ) : ℝ) : ℂ) * Complex.I

/-- The complex linear phase, considered as an \(\mathbb R\)-linear map. -/
def liftedFourierPhase (b : Box) (k : ModeAssignment b.particles) :
    LiftedConfiguration b →L[ℝ] ℂ :=
  ∑ p : Direction b, kineticFactor b k p • Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj p.2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj p.1))

theorem liftedFourierPhase_apply (b : Box) (k : ModeAssignment b.particles)
    (Y : LiftedConfiguration b) :
    liftedFourierPhase b k Y = ∑ p : Direction b, kineticFactor b k p * (Y p.1 p.2 : ℂ) := by
  simp only [liftedFourierPhase, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]

private theorem liftedFourierPhase_single (b : Box) (k : ModeAssignment b.particles) (p : Direction b) :
    liftedFourierPhase b k (Pi.single p.1 (Pi.single p.2 1)) = kineticFactor b k p := by
  classical
  rw [liftedFourierPhase_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    by_cases hfirst : q.1 = p.1
    · have hsecond : q.2 ≠ p.2 := fun hsecond ↦ hq (Prod.ext hfirst hsecond)
      simp [hfirst, hsecond]
    · simp [hfirst]
  · simp

theorem configurationWave_projectConfiguration (b : Box) (k : ModeAssignment b.particles)
    (Y : LiftedConfiguration b) :
    configurationWave b k (projectConfiguration b Y) =
      ((Real.sqrt (b.volume ^ b.particles))⁻¹ : ℝ) * Complex.exp (liftedFourierPhase b k Y) := by
  rw [configurationWave_apply, liftedFourierPhase_apply, Complex.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  rw [projectConfiguration, fourier_coe_apply]
  congr 1
  simp only [kineticFactor, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, div_eq_mul_inv, Complex.ofReal_inv]
  ring

/-- Differentiating the normalized wave along a position coordinate gives the
momentum multiplier times the wave, also at points on a chosen torus seam. -/
theorem coordinateDerivative_configurationWave (b : Box) (k : ModeAssignment b.particles)
    (p : Direction b) (X : Configuration b) :
    coordinateDerivative b (configurationWave b k) p X =
      kineticFactor b k p * configurationWave b k X := by
  let Y := liftConfiguration b X
  let c : ℂ := ((Real.sqrt (b.volume ^ b.particles))⁻¹ : ℝ)
  have hd : HasFDerivAt (fun Z ↦ configurationWave b k (projectConfiguration b Z))
      (c • (Complex.exp (liftedFourierPhase b k Y) • liftedFourierPhase b k)) Y := by
    have heq : (fun Z ↦ configurationWave b k (projectConfiguration b Z)) =
        c • (fun Z ↦ Complex.exp (liftedFourierPhase b k Z)) := by
      funext Z
      exact configurationWave_projectConfiguration b k Z
    rw [heq]
    exact ((liftedFourierPhase b k).hasFDerivAt (x := Y)).cexp.const_smul c
  unfold coordinateDerivative
  rw [hd.fderiv]
  change c * (Complex.exp (liftedFourierPhase b k Y) *
      liftedFourierPhase b k (Pi.single p.1 (Pi.single p.2 1))) = _
  rw [liftedFourierPhase_single]
  have hw := configurationWave_projectConfiguration b k Y
  rw [project_liftConfiguration] at hw
  rw [hw]
  unfold c
  ring

theorem momentumNorm_sq_eq_sum (L : SideLength) (k : Mode) :
    momentumNorm L k ^ 2 = ∑ j : Fin 3, (2 * Real.pi / L.val * (k j : ℝ)) ^ 2 := by
  unfold momentumNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The gradient data from the preceding derivative formula have the free
energy prescribed by the observed occupation. -/
theorem configurationFourierBasis_kineticEnergy (b : Box) (k : ModeAssignment b.particles) :
    (∑ p : Direction b, ‖kineticFactor b k p • configurationFourierBasis b k‖ ^ 2) =
      occupationKineticEnergy b.side (assignmentOccupation k) := by
  rw [occupationKineticEnergy_assignment]
  simp only [(configurationFourierBasis b).orthonormal.norm_eq_one, norm_smul, mul_one,
    kineticFactor, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    momentumNorm_sq_eq_sum]
  simp_rw [← abs_mul, sq_abs]
  exact Fintype.sum_prod_type (fun p : Direction b ↦ (2 * Real.pi / b.side.val * (k p.1 p.2 : ℝ)) ^ 2)

end
end BoseEinstein
