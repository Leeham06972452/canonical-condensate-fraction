import BoseEinstein.Kinetic
import BoseEinstein.OccupationBasis
import BoseEinstein.ProductDensities

/-!
# Canonical ideal-gas partition function

Every finite particle sector has a finite ideal trace at positive temperature.
The labelled Gaussian trace bounds the occupation trace by choosing one
representative per occupation.
-/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

private theorem summable_int_gaussian {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℤ ↦ Real.exp (-a * (j : ℝ) ^ 2)) := by
  have hnat : Summable (fun j : ℕ ↦ Real.exp (-a * (j : ℝ) ^ 2)) :=
    Real.summable_exp_nat_mul_of_ge (neg_lt_zero.2 ha) (fun j ↦ by
      exact_mod_cast (show j ≤ j ^ 2 from by simpa only [pow_two] using Nat.le_mul_self j))
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa only [Int.cast_natCast] using hnat,
    by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat⟩

private theorem summable_product {α : Type*} {f : α → ℝ} (hf : Summable f) (h₀ : 0 ≤ f)
    (d : ℕ) : Summable (fun k : Fin d → α ↦ ∏ j : Fin d, f (k j)) := by
  induction d with
  | zero =>
    let := Fintype.ofFinite (Fin 0 → α)
    exact (hasSum_fintype _).summable
  | succ d ih =>
    have hprod : Summable (fun x : α × (Fin d → α) ↦ f x.1 * ∏ j : Fin d, f (x.2 j)) :=
      Summable.mul_of_nonneg (f := f) (g := fun k : Fin d → α ↦ ∏ j : Fin d, f (k j))
        hf ih h₀ (fun k ↦ Finset.prod_nonneg fun j _ ↦ h₀ (k j))
    apply (Fin.consEquiv (fun _ : Fin (d + 1) ↦ α)).summable_iff.mp
    exact hprod.congr (fun x ↦ by
      change _ = ∏ j : Fin (d + 1), f (Fin.cons (α := fun _ : Fin (d + 1) ↦ α) x.1 x.2 j)
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ])

/-- The free one-particle Gibbs weight of a torus momentum. -/
def oneParticleBoltzmannWeight (L : SideLength) (T : Temperature) (k : Mode) : ℝ :=
  Real.exp (-momentumNorm L k ^ 2 / T.val)

private def gaussianParameter (L : SideLength) (T : Temperature) : ℝ :=
  (2 * Real.pi / L.val) ^ 2 / T.val

private theorem gaussianParameter_pos (L : SideLength) (T : Temperature) :
    0 < gaussianParameter L T :=
  div_pos (pow_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) L.property) _) T.property

private theorem oneParticleBoltzmannWeight_prod (L : SideLength) (T : Temperature) (k : Mode) :
    oneParticleBoltzmannWeight L T k =
      ∏ j : Fin 3, Real.exp (-gaussianParameter L T * (k j : ℝ) ^ 2) := by
  rw [oneParticleBoltzmannWeight, ← Real.exp_sum, momentumNorm_sq_eq_sum,
    ← Finset.sum_neg_distrib, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold gaussianParameter
  ring

theorem summable_oneParticleBoltzmannWeight (L : SideLength) (T : Temperature) :
    Summable (oneParticleBoltzmannWeight L T) := by
  exact (summable_product (summable_int_gaussian (gaussianParameter_pos L T))
    (fun _ ↦ Real.exp_nonneg _) 3).congr (fun k ↦ (oneParticleBoltzmannWeight_prod L T k).symm)

/-- The one-particle heat trace with the physical kinetic normalization. -/
def oneParticleHeatTrace (L : SideLength) (T : Temperature) : ℝ :=
  ∑' k, oneParticleBoltzmannWeight L T k

theorem oneParticleHeatTrace_pos (L : SideLength) (T : Temperature) :
    0 < oneParticleHeatTrace L T :=
  (summable_oneParticleBoltzmannWeight L T).tsum_pos (fun _ ↦ Real.exp_nonneg _) 0
    (Real.exp_pos _)


private theorem tsum_int_gaussian_le {a : ℝ} (ha : 0 < a) :
    (∑' j : ℤ, Real.exp (-a * (j : ℝ) ^ 2)) ≤ 1 + Real.sqrt (Real.pi / a) := by
  let g (x : ℝ) := Real.exp (-a * x ^ 2)
  have hanti : AntitoneOn g (Set.Ici 0) := by
    intro x hx y _ hxy
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2) (by linarith))
  have htail := hanti.tsum_add_one_le_integral (integrable_exp_neg_mul_sq ha).integrableOn
    (fun _ _ ↦ Real.exp_nonneg _)
  change (∑' j : ℕ, g (↑(j + 1) : ℝ)) ≤ ∫ x in Set.Ioi 0, Real.exp (-a * x ^ 2) at htail
  rw [integral_gaussian_Ioi] at htail
  have heven : Function.Even (fun j : ℤ ↦ g (j : ℝ)) := by
    intro j
    simp only [g, Int.cast_neg, neg_sq]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven (summable_int_gaussian ha)]
  simp only [Int.cast_natCast, Int.cast_zero, tsum_pnat_eq_tsum_succ (f := fun j ↦ g (j : ℝ)), two_nsmul]
  have hzero : g 0 = 1 := by simp [g]
  linarith

/-- Gaussian lattice bound for the one-particle trace. The ratio
\(L\sqrt T/(2\sqrt\pi)\) is the side in thermal wavelength units. -/
theorem oneParticleHeatTrace_le (L : SideLength) (T : Temperature) :
    oneParticleHeatTrace L T ≤ (1 + L.val * Real.sqrt T.val / (2 * Real.sqrt Real.pi)) ^ 3 := by
  let a := gaussianParameter L T
  let g (j : ℤ) := Real.exp (-a * (j : ℝ) ^ 2)
  have ha : 0 < a := gaussianParameter_pos L T
  have hg : Summable g := summable_int_gaussian ha
  have hgn (j : ℤ) : 0 ≤ g j := Real.exp_nonneg _
  have htotal : 0 ≤ ∑' j, g j := tsum_nonneg hgn
  have hrows (k : Mode) :
      ENNReal.ofReal (oneParticleBoltzmannWeight L T k) = ∏ i : Fin 3, ENNReal.ofReal (g (k i)) := by
    rw [oneParticleBoltzmannWeight_prod]
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hgn (k i))
  have hE : ENNReal.ofReal (oneParticleHeatTrace L T) = ENNReal.ofReal ((∑' j, g j) ^ 3) := by
    rw [oneParticleHeatTrace,
      ENNReal.ofReal_tsum_of_nonneg (f := oneParticleBoltzmannWeight L T)
        (fun _ ↦ Real.exp_nonneg _) (summable_oneParticleBoltzmannWeight L T),
      ENNReal.ofReal_pow htotal]
    simp_rw [hrows]
    rw [tsum_fintype_prod_ennreal (f := fun (_ : Fin 3) j ↦ ENNReal.ofReal (g j))
      (fun _ ↦ measurable_of_countable _), ← ENNReal.ofReal_tsum_of_nonneg hgn hg]
    simp
  have he : oneParticleHeatTrace L T = (∑' j, g j) ^ 3 :=
    ENNReal.ofReal_eq_ofReal_iff (oneParticleHeatTrace_pos L T).le (pow_nonneg htotal _)
      |>.mp hE
  have hscale : Real.sqrt (Real.pi / a) = L.val * Real.sqrt T.val / (2 * Real.sqrt Real.pi) := by
    have hs : (L.val * Real.sqrt T.val / (2 * Real.sqrt Real.pi)) ^ 2 = Real.pi / a := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt T.property.le, Real.sq_sqrt Real.pi_pos.le]
      dsimp only [a, gaussianParameter]
      field_simp [L.property.ne', T.property.ne', Real.pi_ne_zero]
    rw [← hs, Real.sqrt_sq (div_nonneg (mul_nonneg L.property.le (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))]
  rw [he, ← hscale]
  exact pow_le_pow_left₀ htotal (tsum_int_gaussian_le ha) 3

private theorem summable_labelled_idealWeights (b : Box) (T : Temperature) :
    Summable (fun k : ModeAssignment b.particles ↦
      boltzmannWeight (occupationKineticEnergy b.side) T (assignmentOccupation k)) := by
  refine (summable_product (summable_oneParticleBoltzmannWeight b.side T)
    (fun _ ↦ Real.exp_nonneg _) b.particles).congr (fun k ↦ ?_)
  rw [boltzmannWeight, occupationKineticEnergy_assignment, ← Finset.sum_neg_distrib, Finset.sum_div]
  simp only [oneParticleBoltzmannWeight, ← Real.exp_sum]

theorem summable_idealBoltzmannWeights (b : Box) (T : Temperature) :
    Summable (boltzmannWeight (occupationKineticEnergy (N := b.particles) b.side) T) := by
  let chooseAssignment : Occupation b.particles → ModeAssignment b.particles :=
    Function.surjInv (assignmentOccupation_surjective b.particles)
  have hchoose : Function.RightInverse chooseAssignment assignmentOccupation :=
    Function.rightInverse_surjInv (assignmentOccupation_surjective b.particles)
  exact ((summable_labelled_idealWeights b T).comp_injective hchoose.injective).congr
    (fun n ↦ by simp only [Function.comp_apply, hchoose n])

/-- The ideal canonical occupation law in the sector of exactly \(N\) particles. -/
def idealOccupationDistribution (b : Box) (T : Temperature) :
    ProbabilityMeasure (Occupation b.particles) :=
  let _ : Nonempty (Occupation b.particles) := ⟨assignmentOccupation (fun _ ↦ 0)⟩
  (boltzmannPMF (occupationKineticEnergy b.side) T
    (summable_idealBoltzmannWeights b T)).toMeasure.toProbabilityMeasure

/-- Measuring an ideal energy eigenvector gives its own occupation with
probability one, so the spectral Gibbs measurement is the canonical weight law. -/
theorem idealOccupationDistribution_eq_spectral (b : Box) (T : Temperature) :
    let _ : Nonempty (Occupation b.particles) := ⟨assignmentOccupation (fun _ ↦ 0)⟩
    idealOccupationDistribution b T = bosonicSpectralOccupationDistribution b
      (occupationKineticEnergy b.side) (occupationBasis b) (occupationBasis b).orthonormal T
      (summable_idealBoltzmannWeights b T) := by
  classical
  let : Nonempty (Occupation b.particles) := ⟨assignmentOccupation (fun _ ↦ 0)⟩
  have hBorn (n : Occupation b.particles) :
      bornPMF (occupationBasis b) (occupationBasis b n)
        ((occupationBasis b).orthonormal.norm_eq_one n) = PMF.pure n := by
    ext m
    simp only [bornPMF_apply, HilbertBasis.repr_apply_apply,
      orthonormal_iff_ite.mp (occupationBasis b).orthonormal, PMF.pure_apply]
    split_ifs <;> simp
  simp only [idealOccupationDistribution, bosonicSpectralOccupationDistribution,
    spectralOccupationDistribution, spectralOccupationPMF, hBorn, PMF.bind_pure]

end
end BoseEinstein
