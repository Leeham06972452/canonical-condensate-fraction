import BoseEinstein.SharpLocalScatteringDerivatives
import BoseEinstein.SharpScatteringPairFormSlice

/-!
# Fourier control of the local scattering derivative moments

Doubled balls around isolated partners cost at most 27 copies of the
one-position moment. Integrating the remaining coordinates then gives
the Fourier occupation moments that control the replacement errors.
-/

namespace BoseEinstein

open Filter MeasureTheory Metric
open scoped Classical ContDiff

noncomputable section

/-- The Cartesian counterpart of the Euclidean scattering derivative moment. -/
def torusScatteringDerivativeMoment (b : Box) (i : Fin b.particles) (m : ℕ) (l : ℝ)
    (ψ : Configuration b → ℂ) (X : Configuration b) : ℝ :=
  ‖configurationPositionIteratedDerivative b i m ψ X‖ ^ 2 +
    l ^ 2 * ‖configurationPositionIteratedDerivative b i (m + 1) ψ X‖ ^ 2 +
    l ^ 4 * ‖configurationPositionIteratedDerivative b i (m + 2) ψ X‖ ^ 2

theorem torusScatteringDerivativeMoment_nonneg (b : Box) (i : Fin b.particles) (m : ℕ) (l : ℝ)
    (ψ : Configuration b → ℂ) (X : Configuration b) :
    0 ≤ torusScatteringDerivativeMoment b i m l ψ X := by
  unfold torusScatteringDerivativeMoment
  positivity

theorem continuous_torusScatteringDerivativeMoment_polynomial (b : Box) (i : Fin b.particles)
    (m : ℕ) (l : ℝ) (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ) :
    Continuous (torusScatteringDerivativeMoment b i m l (configurationFourierPolynomial b S c)) := by
  have h (k : ℕ) := (continuous_configurationPositionIteratedDerivative_polynomial b i k S c).norm.pow 2
  exact ((h m).add (continuous_const.mul (h (m + 1)))).add (continuous_const.mul (h (m + 2)))

theorem integrable_torusScatteringDerivativeMoment (b : Box) (i : Fin b.particles) (m : ℕ) (l : ℝ)
    (ψ : Configuration b → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Z : LiftedConfiguration b ↦ ψ (projectConfiguration b Z))) :
    Integrable (torusScatteringDerivativeMoment b i m l ψ) := by
  have h (k : ℕ) := integrable_configurationPositionIteratedDerivative_norm_sq b i k ψ hψ
  exact ((h m).add ((h (m + 1)).const_mul (l ^ 2))).add ((h (m + 2)).const_mul (l ^ 4))

set_option maxHeartbeats 1000000 in
theorem integrable_torusScatteringDerivativeMoment_slice (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (m : ℕ) (l : ℝ) (ψ : Configuration (localTorusSliceBox L n) → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Z : LiftedConfiguration (localTorusSliceBox L n) ↦
      ψ (projectConfiguration (localTorusSliceBox L n) Z))) :
    Integrable (fun Y : Fin n → Torus L ↦ ∫ x : Torus L,
      torusScatteringDerivativeMoment (localTorusSliceBox L n) i m l ψ (i.insertNth x Y)) := by
  let b := localTorusSliceBox L n
  let F := torusScatteringDerivativeMoment b i m l ψ
  have hF : Integrable F := integrable_torusScatteringDerivativeMoment b i m l ψ hψ
  exact (localCell_integral_insertNth (μ := (volume : Measure (Torus L))) i F hF).2

private theorem continuous_insertNth_fixedBath (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (Y : Fin n → Torus L) :
    Continuous (fun x : Torus L ↦ (i.insertNth x Y : Configuration (localTorusSliceBox L n))) := by
  apply continuous_pi
  exact i.succAboveCases (by
      simp only [Fin.insertNth_apply_same]
      exact continuous_id)
    (fun j ↦ by simpa only [Fin.insertNth_apply_succAbove] using
      (continuous_const : Continuous (fun _ : Torus L ↦ Y j)))

private theorem localScatteringDerivativeMoment_slice_le (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (Y : Fin n → Torus L) (z : Torus L) (m : ℕ) (l : ℝ)
    (ψ : Configuration (localTorusSliceBox L n) → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Z : LiftedConfiguration (localTorusSliceBox L n) ↦
      ψ (projectConfiguration (localTorusSliceBox L n) Z))) (x : Position) :
    localScatteringDerivativeMoment (torusScatteringSlice L i Y z ψ) m l x ≤
      torusScatteringDerivativeMoment (localTorusSliceBox L n) i m l ψ
        (i.insertNth (torusProjectLocalPosition L z x) Y) := by
  have h (k : ℕ) := pow_le_pow_left₀ (norm_nonneg _)
    (norm_iteratedFDeriv_torusScatteringSlice_le L i Y z ψ hψ k x) 2
  exact add_le_add (add_le_add (h m) (mul_le_mul_of_nonneg_left (h (m + 1)) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (h (m + 2)) (by positivity))

/-- The local doubled-ball moments can be charged to a single torus slice
with the packing factor 27. -/
theorem sum_torusScatteringSlice_derivativeMoment_le (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (Y : Fin n → Torus L) (s : Finset (Fin n)) {l : ℝ}
    (hl : 0 < l) (hSmall : 3 * l ≤ L.val / 2) (m : ℕ)
    (ψ : Configuration (localTorusSliceBox L n) → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Z : LiftedConfiguration (localTorusSliceBox L n) ↦
      ψ (projectConfiguration (localTorusSliceBox L n) Z)))
    (hF : Continuous (torusScatteringDerivativeMoment (localTorusSliceBox L n) i m l ψ)) :
    (∑ j ∈ isolatedTorusScatteringPartners L s Y l, ∫ x in closedBall (0 : Position) (2 * l),
      localScatteringDerivativeMoment (torusScatteringSlice L i Y (Y j) ψ) m l x) ≤
      27 * ∫ x : Torus L, torusScatteringDerivativeMoment (localTorusSliceBox L n) i m l ψ
        (i.insertNth x Y) := by
  let b := localTorusSliceBox L n
  let F (x : Torus L) := torusScatteringDerivativeMoment b i m l ψ (i.insertNth x Y)
  let J := isolatedTorusScatteringPartners L s Y l
  let B (j : Fin n) := scatteringTorusBall L (Y j) (2 * l)
  have hFcont : Continuous F := hF.comp (continuous_insertNth_fixedBath L i Y)
  have hFint : Integrable F := hFcont.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _))
  have hF₀ (x : Torus L) : 0 ≤ F x := torusScatteringDerivativeMoment_nonneg b i m l ψ _
  have hChart : 2 * l ≤ L.val / 2 := by linarith only [hl, hSmall]
  have hBall : closedBall (0 : Position) (2 * l) =ᵐ[volume] ball 0 (2 * l) :=
    (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : Position) (2 * l)).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  have hLocal (j : Fin n) :
      (∫ x in closedBall (0 : Position) (2 * l),
        localScatteringDerivativeMoment (torusScatteringSlice L i Y (Y j) ψ) m l x) ≤
        ∫ x in B j, F x := by
    rw [setIntegral_congr_set hBall]
    have hD := contDiff_torusScatteringSlice L i Y (Y j) ψ hψ
    have hC (k : ℕ) := (hD.continuous_iteratedFDeriv (m := k) (by simp)).norm.pow 2
    have hC' : Continuous (localScatteringDerivativeMoment (torusScatteringSlice L i Y (Y j) ψ) m l) :=
      ((hC m).add (continuous_const.mul (hC (m + 1)))).add (continuous_const.mul (hC (m + 2)))
    have hLow : IntegrableOn (localScatteringDerivativeMoment (torusScatteringSlice L i Y (Y j) ψ) m l)
        (ball (0 : Position) (2 * l)) :=
      (hC'.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Position) (2 * l))).mono_set
        ball_subset_closedBall
    have hp := measurePreserving_torusProjectLocalPosition_scatteringBall L (Y j) hChart
    calc
      _ ≤ ∫ x in ball (0 : Position) (2 * l), F (torusProjectLocalPosition L (Y j) x) :=
        integral_mono_ae hLow (hp.integrable_comp_of_integrable hFint.integrableOn)
          (Eventually.of_forall (localScatteringDerivativeMoment_slice_le L i Y (Y j) m l ψ hψ))
      _ = _ := integral_torusProjectLocalPosition_scatteringBall_eq L (Y j) hChart F hFcont.measurable
  have hOverlap (x : Torus L) : (J.filter (fun j ↦ x ∈ B j)).card ≤ 27 := by
    refine (Finset.card_le_card ?_).trans
      (card_isolatedTorusScatteringPartners_double_le L s Y hl hSmall x)
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hk'.1, le_of_lt hk'.2⟩
  exact (Finset.sum_le_sum (fun j _ ↦ hLocal j)).trans (by
    simpa only [Nat.cast_ofNat] using sum_setIntegral_le_of_card_overlap J B
      (fun j ↦ measurableSet_scatteringTorusBall L (Y j) (2 * l)) F hFint hF₀ 27 hOverlap)

/-- The bath and label integral of the low-position moment is bounded by
three consecutive occupation moments. Orders one through four suffice
for the gradient and Hessian cases. -/
theorem sum_integrated_torusScatteringLowMoment_le_occupation (L : SideLength) {n : ℕ} (P l : ℝ)
    (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ) (j : ℕ) :
    let b := localTorusSliceBox L n
    let low (i : Fin (n + 1)) :=
      filteredPositionFourierPolynomial b S c (fun k ↦ momentumNorm L k ≤ P) i
    let G (k : ℕ) := finiteFourierOccupationExpectation b S c (lowMomentumMoment L P k)
    (∑ i : Fin (n + 1), ∫ Y : Fin n → Torus L, ∫ x : Torus L,
      torusScatteringDerivativeMoment b i (j + 1) l (low i) (i.insertNth x Y)) ≤
      (3 : ℝ) ^ (j + 3) * (G j + l ^ 2 * G (j + 1) + l ^ 4 * G (j + 2)) := by
  intro b low G
  let D (i : Fin (n + 1)) (m : ℕ) (X : Configuration b) :=
    ‖configurationPositionIteratedDerivative b i m (low i) X‖ ^ 2
  let T (m : ℕ) := ∑ i : Fin (n + 1), ∫ X, D i m X
  have hLow (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun Z : LiftedConfiguration b ↦
      low i (projectConfiguration b Z)) := contDiff_configurationFourierPolynomial_lift b S _
  have hD (i : Fin (n + 1)) (m : ℕ) : Integrable (D i m) :=
    integrable_configurationPositionIteratedDerivative_norm_sq b i m (low i) (hLow i)
  have hSplit (i : Fin (n + 1)) :
      (∫ Y : Fin n → Torus L, ∫ x : Torus L, torusScatteringDerivativeMoment b i (j + 1) l
        (low i) (i.insertNth x Y)) =
      (∫ X, D i (j + 1) X) + l ^ 2 * (∫ X, D i (j + 2) X) + l ^ 4 * ∫ X, D i (j + 3) X := by
    have h₂ := (hD i (j + 2)).const_mul (l ^ 2)
    have h₃ := (hD i (j + 3)).const_mul (l ^ 4)
    have h₁₂ : Integrable (fun X ↦ D i (j + 1) X + l ^ 2 * D i (j + 2) X) :=
      (hD i (j + 1)).add h₂
    calc
      _ = ∫ X, torusScatteringDerivativeMoment b i (j + 1) l (low i) X :=
        (localCell_integral_insertNth (μ := (volume : Measure (Torus L))) i _
          (integrable_torusScatteringDerivativeMoment b i (j + 1) l (low i) (hLow i))).1.symm
      _ = _ := by
        change (∫ X, D i (j + 1) X + l ^ 2 * D i (j + 2) X + l ^ 4 * D i (j + 3) X) = _
        rw [integral_add h₁₂ h₃, integral_add (hD i (j + 1)) h₂,
          integral_const_mul, integral_const_mul]
  simp only [hSplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  change T (j + 1) + l ^ 2 * T (j + 2) + l ^ 4 * T (j + 3) ≤ _
  have hT (k : ℕ) (hk : k ≤ j + 2) : T (k + 1) ≤ (3 : ℝ) ^ (j + 3) * G k :=
    (sum_filteredLowDerivativeSq_le_occupation b P S c k).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
        (finiteFourierOccupationExpectation_nonneg b S c _ (lowMomentumMoment_nonneg L P k)))
  calc
    _ ≤ (3 : ℝ) ^ (j + 3) * G j + l ^ 2 * ((3 : ℝ) ^ (j + 3) * G (j + 1)) +
        l ^ 4 * ((3 : ℝ) ^ (j + 3) * G (j + 2)) :=
      add_le_add (add_le_add (hT j (by omega)) (mul_le_mul_of_nonneg_left (hT (j + 1) (by omega))
        (sq_nonneg _))) (mul_le_mul_of_nonneg_left (hT (j + 2) le_rfl) (by positivity))
    _ = _ := by ring

end
end BoseEinstein
