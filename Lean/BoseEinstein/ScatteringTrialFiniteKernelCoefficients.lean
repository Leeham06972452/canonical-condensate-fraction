import BoseEinstein.ScatteringTrialIndependentMatrixProducts
import BoseEinstein.ScatteringTrialKernelPointwise

/-!
# The finite loop coefficients are weighted integrals of the Fourier kernel
-/

namespace BoseEinstein

open MeasureTheory Matrix WithLp
open scoped ENNReal Matrix ComplexConjugate BigOperators InnerProductSpace
open private integrable_scatteringFourierWeight_entry from BoseEinstein.ScatteringTrialFourierWeightComplement

noncomputable section

/-- Finite Fourier approximation to the massive thermal kernel in real space. -/
def scatteringFiniteSpatialKernel (L : SideLength) (β m : ℝ) (A : Finset Mode) (x y : Torus L) : ℂ :=
  ∑ k : A, scatteringThermalKernelMode L β m y x k.val

private def spatialFeature (L : SideLength) (A : Finset Mode) (q : A → ℝ)
    (g : Torus L → ℝ≥0∞) (x : Torus L) (i : A) : ℂ :=
  (Real.sqrt (q i) : ℂ) * (Real.sqrt (g x).toReal : ℂ) * conj (planeWave L i.val x)

private def spatialFeatureDual (L : SideLength) (A : Finset Mode) (q : A → ℝ)
    (g : Torus L → ℝ≥0∞) (x : Torus L) (i : A) : ℂ :=
  (Real.sqrt (q i) : ℂ) * (Real.sqrt (g x).toReal : ℂ) * planeWave L i.val x

private theorem spatialFeature_mul_dual (L : SideLength) (A : Finset Mode)
    (q : A → ℝ) (g : Torus L → ℝ≥0∞) (x : Torus L) (i j : A) :
    spatialFeature L A q g x i * spatialFeatureDual L A q g x j =
      ((Real.sqrt (q i) : ℂ) * (Real.sqrt (q j) : ℂ)) *
        (((g x).toReal : ℂ) * ⟪planeWave L i.val x, planeWave L j.val x⟫_ℂ) := by
  unfold spatialFeature spatialFeatureDual
  rw [RCLike.inner_apply]
  let s : ℂ := Real.sqrt (g x).toReal
  have hs : s * s = ((g x).toReal : ℂ) := by
    rw [← sq]
    exact (Complex.ofReal_pow _ _).symm.trans (congrArg Complex.ofReal (Real.sq_sqrt ENNReal.toReal_nonneg))
  rw [← hs]
  ring

private theorem spatialFeature_integrable (L : SideLength) (A : Finset Mode)
    (q : A → ℝ) {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) (i j : A) :
    Integrable (fun x ↦ spatialFeature L A q g x i * spatialFeatureDual L A q g x j)
      (volume : Measure (Torus L)) := by
  simp_rw [spatialFeature_mul_dual]
  exact (integrable_scatteringFourierWeight_entry L hg hg₁ i.val j.val).const_mul _

private theorem integrated_spatialFeature (L : SideLength) (A : Finset Mode)
    (q : A → ℝ) {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    scatteringIntegratedMatrix volume (fun x ↦ Matrix.vecMulVec (spatialFeature L A q g x)
      (spatialFeatureDual L A q g x)) =
    scatteringWeightedFugacity q (scatteringFourierWeight L A
      (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg) (fun _ ↦ tsub_le_self)) := by
  let K := scatteringFourierWeight L A (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg)
    (fun _ ↦ tsub_le_self)
  let H := scatteringFourierWeight L A hg hg₁
  let R := scatteringFugacityRoot q
  have hComp : K + H = 1 := scatteringFourierWeight_complement L A hg hg₁
  have hH : 1 - K = H := by rw [← hComp, add_sub_cancel_left]
  change _ = R * (1 - K) * R
  rw [hH]
  ext i j
  change (∫ x, spatialFeature L A q g x i * spatialFeatureDual L A q g x j) =
    (diagonal (fun k ↦ (Real.sqrt (q k) : ℂ)) * H *
      diagonal (fun k ↦ (Real.sqrt (q k) : ℂ))) i j
  simp_rw [spatialFeature_mul_dual]
  rw [integral_const_mul, ← scatteringFourierWeight_entry L A hg hg₁ i j,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

private theorem spatialFeature_dot (L : SideLength) (A : Finset Mode) (β m : ℝ)
    (g : Torus L → ℝ≥0∞) (x y : Torus L) :
    let q (k : A) := massiveIdealModeWeight L β m k.val
    spatialFeatureDual L A q g x ⬝ᵥ spatialFeature L A q g y =
      ((Real.sqrt (g x).toReal : ℂ) * (Real.sqrt (g y).toReal : ℂ)) * scatteringFiniteSpatialKernel L β m A x y := by
  intro q
  unfold dotProduct scatteringFiniteSpatialKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold spatialFeatureDual spatialFeature scatteringThermalKernelMode
  let r : ℂ := Real.sqrt (q k)
  have hr : r * r = (q k : ℂ) := by
    rw [← sq]
    exact (Complex.ofReal_pow _ _).symm.trans (congrArg Complex.ofReal (Real.sq_sqrt (Real.exp_nonneg _)))
  change r * _ * _ * (r * _ * _) = _ * ((q k : ℂ) * _ * _)
  rw [← hr]
  ring

/-- The exact finite weighted cyclic trace is the integral of the
product of the corresponding finite Fourier kernels around the list. -/
theorem scatteringFiniteSpatialLoopCoefficient (L : SideLength) (A : Finset Mode) (β m : ℝ)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) (n : ℕ) :
    let q (k : A) := massiveIdealModeWeight L β m k.val
    let S := scatteringWeightedFugacity q (scatteringFourierWeight L A
      (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg) (fun _ ↦ tsub_le_self))
    (∫ X : Fin (n + 1) → Torus L, (∏ i, ((g (X i)).toReal : ℂ)) *
      ∏ i, scatteringFiniteSpatialKernel L β m A (X i) (X (finRotate (n + 1) i))) =
      (S ^ (n + 1)).trace := by
  intro q S
  let u := spatialFeature L A q g
  let v := spatialFeatureDual L A q g
  have h := integral_scatteringRankOne_cycle (volume : Measure (Torus L)) u v
    (spatialFeature_integrable L A q hg hg₁) n
  rw [integrated_spatialFeature L A q hg hg₁] at h
  refine (integral_congr_ae (Filter.Eventually.of_forall (fun X ↦ ?_))).trans h
  simp_rw [show ∀ i : Fin (n + 1), v (X i) ⬝ᵥ u (X (finRotate (n + 1) i)) =
    _ from fun i ↦ spatialFeature_dot L A β m g (X i) (X (finRotate (n + 1) i)),
    Finset.prod_mul_distrib]
  rw [Equiv.prod_comp (finRotate (n + 1)) (fun i ↦ (Real.sqrt (g (X i)).toReal : ℂ))]
  have hSquare : (∏ i : Fin (n + 1), ((g (X i)).toReal : ℂ)) =
      (∏ i : Fin (n + 1), (Real.sqrt (g (X i)).toReal : ℂ)) *
        ∏ i : Fin (n + 1), (Real.sqrt (g (X i)).toReal : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hSquare]


private theorem zeroModeFeature_endpoints (L : SideLength) (A : Finset Mode) (hA : (0 : Mode) ∈ A)
    (β m : ℝ) {D : ℝ} (hD : 0 ≤ D) (g : Torus L → ℝ≥0∞) (x : Torus L) :
    let q (k : A) := massiveIdealModeWeight L β m k.val
    let z := Real.exp (-(β * m))
    let d := scatteringFiniteThermalDisplacement L A D
    let b : ℂ := (Real.sqrt z : ℂ) * (Real.sqrt (g x).toReal : ℂ) * (Real.sqrt D : ℂ)
    star d ⬝ᵥ spatialFeature L A q g x = b ∧
      spatialFeatureDual L A q g x ⬝ᵥ d = b := by
  intro q z d b
  classical
  let k₀ : A := ⟨0, hA⟩
  have hd₀ : d k₀ = constantOrbitalDisplacement L D := by
    rw [show d k₀ = scatteringFiniteThermalDisplacement L A D k₀ from rfl,
      scatteringFiniteThermalDisplacement, ite_eq_left rfl]
  have hd (k : A) (hk : k ≠ k₀) : d k = 0 := by
    have hk' : k.val ≠ 0 := fun h ↦ hk (Subtype.ext h)
    exact ite_eq_right hk'
  have hq : q k₀ = z := by
    change massiveIdealModeWeight L β m 0 = Real.exp (-(β * m))
    rw [massiveIdealModeWeight, idealModeGap, momentumNorm_sq_eq_sum]
    simp
  have hAmp : constantOrbitalDisplacement L D * planeWave L 0 x = (Real.sqrt D : ℂ) := by
    rw [constantOrbitalDisplacement, planeWave_zero, Real.sqrt_mul hD, Complex.ofReal_mul,
      mul_assoc, mul_inv_cancel₀, mul_one]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pow_pos L.property 3)).ne'
  constructor
  · rw [dotProduct, Fintype.sum_eq_single k₀]
    · change conj (d k₀) * spatialFeature L A q g x k₀ = _
      rw [hd₀, spatialFeature, hq]
      have hconj : conj (constantOrbitalDisplacement L D) = constantOrbitalDisplacement L D := Complex.conj_ofReal _
      have hWave : conj (planeWave L 0 x) = planeWave L 0 x := by rw [planeWave_zero, map_inv₀, Complex.conj_ofReal]
      rw [hconj]
      change constantOrbitalDisplacement L D * ((Real.sqrt z : ℂ) *
        (Real.sqrt (g x).toReal : ℂ) * conj (planeWave L 0 x)) = _
      rw [hWave]
      rw [show constantOrbitalDisplacement L D * ((Real.sqrt z : ℂ) *
        (Real.sqrt (g x).toReal : ℂ) * planeWave L 0 x) =
          ((Real.sqrt z : ℂ) * (Real.sqrt (g x).toReal : ℂ)) *
            (constantOrbitalDisplacement L D * planeWave L 0 x) from by ring, hAmp]
    · intro k hk
      change conj (d k) * _ = 0
      rw [hd k hk, map_zero, zero_mul]
  · rw [dotProduct, Fintype.sum_eq_single k₀]
    · rw [hd₀, spatialFeatureDual, hq, mul_assoc, mul_comm (planeWave L k₀.val x), hAmp]
    · intro k hk
      rw [hd k hk, mul_zero]

private theorem sqrt_weight_open_product {n : ℕ} (s a : Fin (n + 1) → ℂ)
    (hs : ∀ i, s i * s i = a i) :
    s 0 * (∏ i : Fin n, s i.castSucc * s i.succ) * s (Fin.last n) = ∏ i, a i := by
  have hC := Fin.prod_univ_castSucc s
  have hS := Fin.prod_univ_succ s
  rw [Finset.prod_mul_distrib]
  calc
    _ = ((∏ i : Fin n, s i.castSucc) * s (Fin.last n)) * (s 0 * ∏ i : Fin n, s i.succ) := by ring
    _ = (∏ i, s i) * ∏ i, s i := by rw [← hC, ← hS]
    _ = _ := by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun i _ ↦ hs i)

set_option maxHeartbeats 3200000 in
/-- The exact weighted finite open-chain integral is the corresponding
resolvent power coefficient for the actual zero-mode displacement. -/
theorem scatteringFiniteSpatialOpenCoefficient (L : SideLength) (A : Finset Mode) (hA : (0 : Mode) ∈ A)
    (β m : ℝ) {D : ℝ} (hD : 0 ≤ D) {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1)
    (n : ℕ) :
    let q (k : A) := massiveIdealModeWeight L β m k.val
    let z := Real.exp (-(β * m))
    let S := scatteringWeightedFugacity q (scatteringFourierWeight L A
      (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg) (fun _ ↦ tsub_le_self))
    let d := scatteringFiniteThermalDisplacement L A D
    ((D * z : ℝ) : ℂ) *
      (∫ X : Fin (n + 1) → Torus L, (∏ i, ((g (X i)).toReal : ℂ)) *
        ∏ i : Fin n, scatteringFiniteSpatialKernel L β m A (X i.castSucc) (X i.succ)) =
      ⟪(toLp 2 d : EuclideanSpace ℂ A), (S ^ (n + 1)).toEuclideanLin (toLp 2 d)⟫_ℂ := by
  intro q z S d
  let u := spatialFeature L A q g
  let v := spatialFeatureDual L A q g
  let C : ℂ := (Real.sqrt z : ℂ) * (Real.sqrt D : ℂ)
  have h := integral_scatteringRankOne_open (volume : Measure (Torus L)) u v
    (spatialFeature_integrable L A q hg hg₁) n (star d) d
  rw [integrated_spatialFeature L A q hg hg₁] at h
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change _ = star d ⬝ᵥ (S ^ (n + 1) *ᵥ d)
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  let s (i : Fin (n + 1)) : ℂ := Real.sqrt (g (X i)).toReal
  let H (i : Fin n) := scatteringFiniteSpatialKernel L β m A (X i.castSucc) (X i.succ)
  have hSqrt (i : Fin (n + 1)) : s i * s i = ((g (X i)).toReal : ℂ) := by
    rw [← sq]
    exact (Complex.ofReal_pow _ _).symm.trans (congrArg Complex.ofReal (Real.sq_sqrt ENNReal.toReal_nonneg))
  have hC : C * C = ((D * z : ℝ) : ℂ) := by
    dsimp only [C]
    rw [← sq, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Real.exp_nonneg _),
      Real.sq_sqrt hD, ← Complex.ofReal_mul, mul_comm]
  have hu : star d ⬝ᵥ u (X 0) = C * s 0 :=
    (zeroModeFeature_endpoints L A hA β m hD g (X 0)).1.trans (by dsimp only [C, s, z]; ac_rfl)
  have hv : v (X (Fin.last n)) ⬝ᵥ d = C * s (Fin.last n) :=
    (zeroModeFeature_endpoints L A hA β m hD g (X (Fin.last n))).2.trans (by dsimp only [C, s, z]; ac_rfl)
  have hPath (i : Fin n) : v (X i.castSucc) ⬝ᵥ u (X i.succ) = (s i.castSucc * s i.succ) * H i :=
    spatialFeature_dot L A β m g (X i.castSucc) (X i.succ)
  rw [hu, hv]
  simp_rw [hPath, Finset.prod_mul_distrib]
  let hs := sqrt_weight_open_product s (fun i ↦ ((g (X i)).toReal : ℂ)) hSqrt
  rw [← hC, ← hs]
  simp only [Finset.prod_mul_distrib, H]
  ring

end
end BoseEinstein

