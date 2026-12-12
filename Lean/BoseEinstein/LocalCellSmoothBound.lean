import BoseEinstein.LocalCubeFreeze
import BoseEinstein.LocalCubeGradientBound
import BoseEinstein.LocalGridMeasureAssembly

/-!
# Multiple occupation for smooth many-particle waves in a Euclidean cell
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped Classical ContDiff

noncomputable section

abbrev LocalConfiguration (n : ℕ) := Fin (n + 1) → Fin 3 → ℝ

/-- The configuration with one position varied and all other positions held fixed. -/
theorem contDiff_localInsertPosition {n : ℕ} (i : Fin (n + 1)) (R : Fin n → Fin 3 → ℝ) :
    ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ (i.insertNth x R : LocalConfiguration n)) := by
  apply contDiff_pi.2
  refine i.succAboveCases ?_ (fun j ↦ ?_)
  · simp only [Fin.insertNth_apply_same]
    change ContDiff ℝ ∞ (id : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    exact contDiff_id
  · simpa only [Fin.insertNth_apply_succAbove] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin 3 → ℝ ↦ R j))

/-- The squared derivative norm in one particle position. -/
def localConfigurationDerivativeSq {n : ℕ} (m : ℕ) (i : Fin (n + 1))
    (w : LocalConfiguration n → ℂ) (z : LocalConfiguration n) : ℝ :=
  ‖iteratedFDeriv ℝ m (fun x ↦ w (i.insertNth x (i.removeNth z))) (z i)‖ ^ 2

/-- The three low-wave derivatives with their scaled local weights. -/
def localConfigurationLowMoment {n : ℕ} (l : ℝ) (i : Fin (n + 1))
    (w : LocalConfiguration n → ℂ) (z : LocalConfiguration n) : ℝ :=
  localConfigurationDerivativeSq 1 i w z + l ^ 2 * localConfigurationDerivativeSq 2 i w z +
    l ^ 4 * localConfigurationDerivativeSq 3 i w z

theorem localConfigurationLowMoment_nonneg {n : ℕ} (l : ℝ) (i : Fin (n + 1))
    (w : LocalConfiguration n → ℂ) (z : LocalConfiguration n) :
    0 ≤ localConfigurationLowMoment l i w z := by
  unfold localConfigurationLowMoment localConfigurationDerivativeSq
  positivity

/-- The scaled radial pair potential multiplied by the squared full wave. -/
def localConfigurationPairWeight {n : ℕ} (f : ℝ → ℝ) (u : ℝ) (ψ : LocalConfiguration n → ℂ)
    (i j : Fin (n + 1)) (z : LocalConfiguration n) : ℝ :=
  localScaledRadialPotential f u (z j) (z i) * ‖ψ z‖ ^ 2

theorem localConfigurationPairWeight_nonneg {n : ℕ} (f : ℝ → ℝ) (f₀ : ∀ r, 0 ≤ f r) (u : ℝ)
    (ψ : LocalConfiguration n → ℂ) (i j : Fin (n + 1)) (z : LocalConfiguration n) :
    0 ≤ localConfigurationPairWeight f u ψ i j z :=
  mul_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg u)) (f₀ _)) (sq_nonneg _)

theorem integrable_localConfigurationPairWeight {n : ℕ} (f : ℝ → ℝ) (hf : Measurable f)
    {M : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (u : ℝ) (ψ : LocalConfiguration n → ℂ)
    (hψ : Integrable (fun z ↦ ‖ψ z‖ ^ 2)) (i j : Fin (n + 1)) :
    Integrable (localConfigurationPairWeight f u ψ i j) := by
  have hV : Measurable (fun z : LocalConfiguration n ↦ localScaledRadialPotential f u (z j) (z i)) :=
    measurable_const.mul (hf.comp
      ((continuous_positionDisplacementNorm.comp ((continuous_apply i).sub (continuous_apply j))).div_const u).measurable)
  refine hψ.bdd_mul (c := (u ^ 2)⁻¹ * M) hV.aestronglyMeasurable (Eventually.of_forall (fun z ↦ ?_))
  change ‖(u ^ 2)⁻¹ * f (positionDisplacementNorm (z i - z j) / u)‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg u))]
  exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 (sq_nonneg u))

set_option maxHeartbeats 1900000 in
/-- The smooth occupied-cell estimate with the local low-wave term
already replaced by the enlarged-cell derivative integral. -/
theorem exists_localSmoothMultipleCell_bound (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ {n : ℕ} (o : Fin 3 → ℝ) {l u : ℝ}, 0 < l → 0 < u → u ≤ l → u * R₀ ≤ l / 2 →
      ∀ (ψ : LocalConfiguration n → ℂ)
        (high low : Fin (n + 1) → LocalConfiguration n → ℂ),
      (∀ i, ContDiff ℝ ∞ (high i)) → (∀ i, ContDiff ℝ ∞ (low i)) →
      (∀ i z, ψ z = high i z + low i z) →
      Integrable (fun z ↦ ‖ψ z‖ ^ 2) →
      (∀ i, Integrable (localConfigurationDerivativeSq 1 i (high i))) →
      (∀ i, Integrable (localConfigurationLowMoment l i (low i))) →
      (u / l ^ 3) * (∫ z, (localMultipleCount (localHalfOpenCube o l) z : ℝ) * ‖ψ z‖ ^ 2) ≤
        A * (∑ i, ∫ z, if z i ∈ localHalfOpenCube o l then
          (selectedCellPartner (localCellLabels (localHalfOpenCube o l) z) i).elim 0
            (fun j ↦ localConfigurationPairWeight f u ψ i j z) else 0) +
        B * (∑ i, ∫ z, if z i ∈ localHalfOpenCube o l then
          localConfigurationDerivativeSq 1 i (high i) z else 0) +
        (C * u / l) * (∑ i, ∫ z, if z i ∈ localGridEnlargedCube o l then
          localConfigurationLowMoment l i (low i) z else 0) := by
  obtain ⟨C₀, hC₀, hGrad⟩ := exists_localCube_gradient_supremum_bound
  let c₀ := (∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) / 8
  let C₁ := 49 * (∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
  let A := 16 / c₀
  let B := 8 * C₁ / c₀ + 36
  let C := 130 * C₀
  have hc₀ : 0 < c₀ := div_pos hPos (by norm_num)
  have hC₁ : 0 ≤ C₁ := mul_nonneg (by norm_num) (Real.rpow_nonneg
    (integral_nonneg (fun x ↦ Real.rpow_nonneg (hf₀ (positionDisplacementNorm x)) _)) _)
  have hA : 0 ≤ A := div_nonneg (by norm_num) hc₀.le
  have hB : 0 ≤ B := add_nonneg (div_nonneg (mul_nonneg (by norm_num) hC₁) hc₀.le) (by norm_num)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hC₀
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  intro n o l u hl hu hul hRad ψ high low hHigh hLow hSplit hMass hKin hMom
  let Q := localHalfOpenCube o l
  let enlarged := localGridEnlargedCube o l
  let T (i : Fin (n + 1)) (R : Fin n → Fin 3 → ℝ) :=
    ∫ x in enlarged, localConfigurationLowMoment l i (low i) (i.insertNth x R)
  let err (i : Fin (n + 1)) (R : Fin n → Fin 3 → ℝ) := (C * u / l) * T i R
  let x₀ : Fin 3 → ℝ := 0
  let μ : Measure (Fin 3 → ℝ) := volume
  have hScale : 0 ≤ C * u / l := div_nonneg (mul_nonneg hC hu.le) hl.le
  have hQ : MeasurableSet Q := measurableSet_localHalfOpenCube o l
  have hEnlarged : MeasurableSet enlarged := measurableSet_localGridEnlargedCube o l
  have hF := integrable_radialProfile_of_bounded f hf hM hSupp
  have hFₚ := integrable_radialProfile_threeHalves_of_bounded f hf hf₀
    (fun r ↦ by simpa only [Real.norm_of_nonneg (hf₀ r)] using hM r) hSupp
  have hErr (i : Fin (n + 1)) :
      Integrable (err i) (Measure.pi (fun _ : Fin n ↦ μ)) :=
    (localCell_setIntegral_insertNth i hEnlarged _ (hMom i)).2.const_mul _
  have hErr₀ (i : Fin (n + 1)) (R : Fin n → Fin 3 → ℝ) : 0 ≤ err i R :=
    mul_nonneg hScale (integral_nonneg (fun x ↦ localConfigurationLowMoment_nonneg ..))
  have hSlice (i : Fin (n + 1)) (R : Fin n → Fin 3 → ℝ) (j : Fin (n + 1))
      (hSel : selectedCellPartner (localCellLabels Q (i.insertNth x₀ R)) i = some j) :
      (u / l ^ 3) * (∫ x in Q, ‖ψ (i.insertNth x R)‖ ^ 2) ≤
        A * (∫ x in Q, localConfigurationPairWeight f u ψ i j (i.insertNth x R)) +
          B * (∫ x in Q, localConfigurationDerivativeSq 1 i (high i) (i.insertNth x R)) + err i R := by
    let y := (i.insertNth x₀ R : LocalConfiguration n) j
    let H (x : Fin 3 → ℝ) := high i (i.insertNth x R)
    let L (x : Fin 3 → ℝ) := low i (i.insertNth x R)
    have hj := Finset.mem_erase.1 (selectedCellPartner_mem _ hSel)
    have hy : y ∈ localClosedCube o l := localHalfOpenCube_subset_closedCube o l
      ((mem_localCellLabels Q (i.insertNth x₀ R : LocalConfiguration n) j).1 hj.2)
    have hSame (x : Fin 3 → ℝ) : (i.insertNth x R : LocalConfiguration n) j = y := by
      have hh : ∀ k : Fin (n + 1), k ≠ i →
          (i.insertNth x R : LocalConfiguration n) k = (i.insertNth x₀ R : LocalConfiguration n) k := by
        refine i.forall_iff_succAbove.2 ⟨fun h ↦ False.elim (h rfl), fun k _ ↦ ?_⟩
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hh j hj.1
    have hH : ContDiff ℝ ∞ H := (hHigh i).comp (contDiff_localInsertPosition i R)
    have hL : ContDiff ℝ ∞ L := (hLow i).comp (contDiff_localInsertPosition i R)
    have hMomEq (x : Fin 3 → ℝ) : localConfigurationLowMoment l i (low i) (i.insertNth x R) =
        ‖iteratedFDeriv ℝ 1 L x‖ ^ 2 + l ^ 2 * ‖iteratedFDeriv ℝ 2 L x‖ ^ 2 +
          l ^ 4 * ‖iteratedFDeriv ℝ 3 L x‖ ^ 2 := by
      simp only [localConfigurationLowMoment, localConfigurationDerivativeSq,
        Fin.removeNth_insertNth, Fin.insertNth_apply_same, L]
    let P := C₀ / l ^ 3 * T i R
    let D := Real.sqrt P
    have hP : 0 ≤ P := mul_nonneg (div_nonneg hC₀ (pow_nonneg hl.le _))
      (integral_nonneg (fun x ↦ localConfigurationLowMoment_nonneg ..))
    have hBD (x : Fin 3 → ℝ) (hx : x ∈ localClosedCube o l) : ‖fderiv ℝ L x‖ ≤ D := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      rw [Real.sq_sqrt hP]
      have h := hGrad o l hl L hL x hx
      simp_rw [← hMomEq] at h
      exact h
    have h := localCube_freezeLowWave o y hl hu hul hy hRad f hf hf₀ hSupp hF hFₚ hPos H L
      (hH.of_le (by simp)) (hL.of_le (by simp)) (Real.sqrt_nonneg _) hBD
    change (u / l ^ 3) * (∫ x in localClosedCube o l, ‖H x + L x‖ ^ 2) ≤
      A * (∫ x in localClosedCube o l, localScaledRadialPotential f u y x * ‖H x + L x‖ ^ 2) +
        B * (∫ x in localClosedCube o l, ‖fderiv ℝ H x‖ ^ 2) + 130 * (u * (D * l) ^ 2) at h
    rw [← restrict_localHalfOpenCube_eq o l] at h
    have hFull (x : Fin 3 → ℝ) : H x + L x = ψ (i.insertNth x R) := (hSplit i _).symm
    have hPairEq (x : Fin 3 → ℝ) :
        localScaledRadialPotential f u y x * ‖ψ (i.insertNth x R)‖ ^ 2 =
          localConfigurationPairWeight f u ψ i j (i.insertNth x R) := by
      unfold localConfigurationPairWeight
      rw [hSame, Fin.insertNth_apply_same]
    have hKinEq (x : Fin 3 → ℝ) : ‖fderiv ℝ H x‖ ^ 2 =
        localConfigurationDerivativeSq 1 i (high i) (i.insertNth x R) := by
      simp only [localConfigurationDerivativeSq, Fin.removeNth_insertNth, Fin.insertNth_apply_same,
        norm_iteratedFDeriv_one, H]
    have hD : 130 * (u * (D * l) ^ 2) = err i R := by
      rw [mul_pow, Real.sq_sqrt hP]
      dsimp only [err, P, C]
      field_simp [hl.ne']
    simp_rw [hFull, hPairEq, hKinEq, hD] at h
    exact h
  have hCell := localMultipleCount_integral_le_of_slices (μ := μ) x₀ hQ (u / l ^ 3) A B hB
    (fun z ↦ ‖ψ z‖ ^ 2) (localConfigurationPairWeight f u ψ)
    (fun i ↦ localConfigurationDerivativeSq 1 i (high i)) err
    hMass (integrable_localConfigurationPairWeight f hf hM u ψ hMass) hKin hErr
    (fun _ _ ↦ sq_nonneg _) hErr₀ hSlice
  have hErrEq (i : Fin (n + 1)) : (∫ R, err i R ∂Measure.pi (fun _ : Fin n ↦ μ)) = (C * u / l) *
      ∫ z, if z i ∈ enlarged then localConfigurationLowMoment l i (low i) z else 0 ∂Measure.pi (fun _ ↦ μ) := by
    dsimp only [err, T]
    rw [integral_const_mul, ← (localCell_setIntegral_insertNth (μ := μ) i hEnlarged _ (hMom i)).1]
  have hSum : (∑ i, ∫ R, err i R ∂Measure.pi (fun _ : Fin n ↦ μ)) =
      (C * u / l) * ∑ i,
        ∫ z, if z i ∈ enlarged then localConfigurationLowMoment l i (low i) z else 0 ∂Measure.pi (fun _ ↦ μ) := by
    simp only [hErrEq, Finset.mul_sum]
  rw [hSum] at hCell
  exact hCell

end
end BoseEinstein
