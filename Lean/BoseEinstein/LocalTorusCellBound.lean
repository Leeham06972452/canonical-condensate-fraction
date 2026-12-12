import BoseEinstein.TorusFourierPositionSlice
import BoseEinstein.LocalCellMultipleIntegral
import BoseEinstein.LocalCubeFreeze
import BoseEinstein.LocalCubeGradientBound

/-!
# The smooth multiple-occupation estimate in a physical torus cell
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped Classical ContDiff

noncomputable section

/-- The squared one-position derivative of a physical wave. -/
def torusPositionDerivativeSq (b : Box) (i : Fin b.particles) (m : ℕ)
    (ψ : Configuration b → ℂ) (X : Configuration b) : ℝ :=
  ‖configurationPositionIteratedDerivative b i m ψ X‖ ^ 2

/-- The local low-derivative moments, with the side-length scaling. -/
def torusPositionLowMoment (b : Box) (i : Fin b.particles) (l : ℝ)
    (ψ : Configuration b → ℂ) (X : Configuration b) : ℝ :=
  torusPositionDerivativeSq b i 1 ψ X + l ^ 2 * torusPositionDerivativeSq b i 2 ψ X +
    l ^ 4 * torusPositionDerivativeSq b i 3 ψ X

theorem torusPositionLowMoment_nonneg (b : Box) (i : Fin b.particles) (l : ℝ)
    (ψ : Configuration b → ℂ) (X : Configuration b) : 0 ≤ torusPositionLowMoment b i l ψ X := by
  unfold torusPositionLowMoment torusPositionDerivativeSq
  positivity

theorem integrable_torusPositionLowMoment (b : Box) (i : Fin b.particles) (l : ℝ)
    (ψ : Configuration b → ℂ)
    (hψ : ContDiff ℝ ∞ (fun X : LiftedConfiguration b ↦ ψ (projectConfiguration b X))) :
    Integrable (torusPositionLowMoment b i l ψ) := by
  have h (m : ℕ) : Integrable (torusPositionDerivativeSq b i m ψ) :=
    integrable_configurationPositionIteratedDerivative_norm_sq b i m ψ hψ
  exact ((h 1).add ((h 2).const_mul (l ^ 2))).add ((h 3).const_mul (l ^ 4))

private theorem measurable_insertNth_constant_others {X : Type*} [MeasurableSpace X] {n : ℕ}
    (i : Fin (n + 1)) (R : Fin n → X) :
    Measurable (fun x : X ↦ (i.insertNth x R : Fin (n + 1) → X)) := by
  refine Measurable.of_eval (i.succAboveCases ?_ (fun j ↦ ?_))
  · simp only [Fin.insertNth_apply_same]
    exact measurable_id
  · simp only [Fin.insertNth_apply_succAbove]
    exact measurable_const

private theorem insertNth_apply_ne_unchanged {X : Type*} {n : ℕ} (i : Fin (n + 1))
    (R : Fin n → X) (x y : X) {j : Fin (n + 1)} (hj : j ≠ i) :
    (i.insertNth x R : Fin (n + 1) → X) j = (i.insertNth y R : Fin (n + 1) → X) j := by
  have h : ∀ k, k ≠ i → (i.insertNth x R : Fin (n + 1) → X) k =
      (i.insertNth y R : Fin (n + 1) → X) k := by
    refine i.forall_iff_succAbove.2 ⟨fun h ↦ False.elim (h rfl), fun k _ ↦ ?_⟩
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  exact h j hj

set_option maxHeartbeats 2300000 in
/-- The one-cell bound for smooth physical torus waves. A nonnegative
physical pair weight may dominate the Cartesian potential on the cell.
This includes periodized interactions and zero weights for a radial
comparison potential inside the excluded hard core. -/
theorem exists_localTorusMultipleCell_bound (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (L : SideLength) {n : ℕ} (o : Fin 3 → ℝ) {l u : ℝ}, 0 < l → 0 < u → u ≤ l →
      u * R₀ ≤ l / 2 → localGridEnlargedCube o l ⊆ localHalfOpenCube 0 L.val →
      let b := localTorusSliceBox L n
      ∀ (ψ : Configuration b → ℂ) (high low : Fin (n + 1) → Configuration b → ℂ),
      (∀ i, ContDiff ℝ ∞ (fun X : LiftedConfiguration b ↦ high i (projectConfiguration b X))) →
      (∀ i, ContDiff ℝ ∞ (fun X : LiftedConfiguration b ↦ low i (projectConfiguration b X))) →
      (∀ i X, ψ X = high i X + low i X) →
      ∀ W : Fin (n + 1) → Fin (n + 1) → Configuration b → ℝ,
      (∀ i j, Measurable (W i j)) → (∀ i j, ∃ D : ℝ, ∀ X, ‖W i j X‖ ≤ D) →
      (∀ i j, i ≠ j → ∀ X,
        localTorusPositionLift L (X i) ∈ localHalfOpenCube o l →
        localTorusPositionLift L (X j) ∈ localHalfOpenCube o l →
        localScaledRadialPotential f u (localTorusPositionLift L (X j)) (localTorusPositionLift L (X i)) *
          ‖ψ X‖ ^ 2 ≤ W i j X) →
      let cube := localTorusPositionLift L ⁻¹' localHalfOpenCube o l
      let enlarged := localTorusPositionLift L ⁻¹' localGridEnlargedCube o l
      (u / l ^ 3) * (∫ X, (localMultipleCount cube X : ℝ) * ‖ψ X‖ ^ 2) ≤
        A * (∑ i, ∫ X, if X i ∈ cube then
          (selectedCellPartner (localCellLabels cube X) i).elim 0 (fun j ↦ W i j X) else 0) +
        B * (∑ i, ∫ X, if X i ∈ cube then torusPositionDerivativeSq b i 1 (high i) X else 0) +
        (C * u / l) * (∑ i, ∫ X, if X i ∈ enlarged then torusPositionLowMoment b i l (low i) X else 0) := by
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
  intro L n o l u hl hu hul hRad hSub b ψ high low hHigh hLow hSplit W hMW hBW hComp
  let Q := localHalfOpenCube o l
  let E := localGridEnlargedCube o l
  let q := localTorusPositionLift L ⁻¹' Q
  let e := localTorusPositionLift L ⁻¹' E
  let μ : Measure (Torus L) := volume
  let ν : Measure (Configuration b) := Measure.pi (fun _ ↦ μ)
  let η : Measure (Fin n → Torus L) := Measure.pi (fun _ ↦ μ)
  let K (i : Fin (n + 1)) := torusPositionDerivativeSq b i 1 (high i)
  let F (i : Fin (n + 1)) := torusPositionLowMoment b i l (low i)
  let T (i : Fin (n + 1)) (R : Fin n → Torus L) := ∫ x in e, F i (i.insertNth x R) ∂μ
  let err (i : Fin (n + 1)) (R : Fin n → Torus L) := (C * u / l) * T i R
  let x₀ : Torus L := 0
  have hQ : MeasurableSet Q := measurableSet_localHalfOpenCube o l
  have hE : MeasurableSet E := measurableSet_localGridEnlargedCube o l
  have hLift := measurePreserving_localTorusPositionLift L
  have hq : MeasurableSet q := hLift.measurable hQ
  have he : MeasurableSet e := hLift.measurable hE
  have hQE : Q ⊆ E := by
    intro x hx j hj
    have h := hx j hj
    change o j ≤ x j ∧ x j < o j + l at h
    exact ⟨by linarith only [h.1, hl.le], by linarith only [h.2, hl.le]⟩
  let _ : IsFiniteMeasure ν := ⟨by
    change (volume : Measure (Configuration b)) univ < ⊤
    rw [configuration_volume_univ]
    exact ENNReal.ofReal_lt_top⟩
  have hFullSmooth : ContDiff ℝ ∞ (fun X : LiftedConfiguration b ↦ ψ (projectConfiguration b X)) := by
    simp_rw [hSplit (0 : Fin (n + 1))]
    exact (hHigh 0).add (hLow 0)
  have hMass : Integrable (fun X : Configuration b ↦ ‖ψ X‖ ^ 2) ν := by
    change Integrable (fun X : Configuration b ↦ ‖ψ X‖ ^ 2) (volume : Measure (Configuration b))
    have h := integrable_configurationPositionIteratedDerivative_norm_sq b 0 0 ψ hFullSmooth
    simpa only [norm_configurationPositionIteratedDerivative_zero] using h
  have hW (i j : Fin (n + 1)) : Integrable (W i j) ν := by
    obtain ⟨D, hD⟩ := hBW i j
    exact (integrable_const D).mono' (hMW i j).aestronglyMeasurable (Eventually.of_forall hD)
  have hK (i : Fin (n + 1)) : Integrable (K i) ν :=
    integrable_configurationPositionIteratedDerivative_norm_sq b i 1 (high i) (hHigh i)
  have hF (i : Fin (n + 1)) : Integrable (F i) ν := integrable_torusPositionLowMoment b i l (low i) (hLow i)
  have hR (i : Fin (n + 1)) : Integrable (err i) η :=
    (localCell_setIntegral_insertNth i he _ (hF i)).2.const_mul _
  have hScale : 0 ≤ C * u / l := div_nonneg (mul_nonneg hC hu.le) hl.le
  have hR₀ (i : Fin (n + 1)) (R : Fin n → Torus L) : 0 ≤ err i R :=
    mul_nonneg hScale (integral_nonneg (fun X ↦ torusPositionLowMoment_nonneg b i l (low i) _))
  have hfInt := integrable_radialProfile_of_bounded f hf hM hSupp
  have hfPow := integrable_radialProfile_threeHalves_of_bounded f hf hf₀
    (fun r ↦ by simpa only [Real.norm_of_nonneg (hf₀ r)] using hM r) hSupp
  have hSlice (i : Fin (n + 1)) (R : Fin n → Torus L) (j : Fin (n + 1))
      (hSel : selectedCellPartner (localCellLabels q (i.insertNth x₀ R)) i = some j) :
      (u / l ^ 3) * (∫ x in q, ‖ψ (i.insertNth x R)‖ ^ 2 ∂μ) ≤
        A * (∫ x in q, W i j (i.insertNth x R) ∂μ) +
          B * (∫ x in q, K i (i.insertNth x R) ∂μ) + err i R := by
    let Z (x : Fin 3 → ℝ) : Configuration b := i.insertNth (localTorusPositionProject L x) R
    let y := localTorusPositionLift L ((i.insertNth x₀ R : Configuration b) j)
    let H (x : Fin 3 → ℝ) := high i (Z x)
    let P (x : Fin 3 → ℝ) := low i (Z x)
    let w (x : Fin 3 → ℝ) := ψ (Z x)
    have hj := Finset.mem_erase.1 (selectedCellPartner_mem _ hSel)
    have hy : y ∈ localClosedCube o l := localHalfOpenCube_subset_closedCube o l
      ((mem_localCellLabels q (i.insertNth x₀ R : Configuration b) j).1 hj.2)
    have hH : ContDiff ℝ ∞ H := contDiff_configuration_insertPosition L i R (high i) (hHigh i)
    have hP : ContDiff ℝ ∞ P := contDiff_configuration_insertPosition L i R (low i) (hLow i)
    have hw : ContDiff ℝ ∞ w := contDiff_configuration_insertPosition L i R ψ hFullSmooth
    have hSame (x : Fin 3 → ℝ) : Z x j = (i.insertNth x₀ R : Configuration b) j :=
      insertNth_apply_ne_unchanged i R _ _ hj.1
    have hLiftW (x : Fin 3 → ℝ) (hx : x ∈ Q) : localTorusPositionLift L (Z x i) = x := by
      dsimp only [Z]
      rw [Fin.insertNth_apply_same, localTorusPositionLift_project_of_mem L x (hSub (hQE hx))]
    have hWCompare (x : Fin 3 → ℝ) (hx : x ∈ Q) :
        localScaledRadialPotential f u y x * ‖w x‖ ^ 2 ≤ W i j (Z x) := by
      have hiQ : localTorusPositionLift L (Z x i) ∈ Q := by rw [hLiftW x hx]; exact hx
      have hjQ : localTorusPositionLift L (Z x j) ∈ Q := by
        rw [hSame x]
        exact (mem_localCellLabels q (i.insertNth x₀ R : Configuration b) j).1 hj.2
      have h := hComp i j (Ne.symm hj.1) (Z x) hiQ hjQ
      rw [hLiftW x hx, hSame x] at h
      exact h
    have hMeasZ : Measurable Z := (measurable_insertNth_constant_others i R).comp
      (continuous_localTorusPositionProject L).measurable
    have hWMeas : Measurable (W i j ∘ Z) := (hMW i j).comp hMeasZ
    have hQFin : (volume : Measure (Fin 3 → ℝ)) Q ≠ ⊤ :=
      (measure_mono (localHalfOpenCube_subset_closedCube o l)).trans_lt (isCompact_localClosedCube o l).measure_lt_top |>.ne
    have hWInt : IntegrableOn (W i j ∘ Z) Q := by
      obtain ⟨D, hD⟩ := hBW i j
      exact Measure.integrableOn_of_bounded hQFin hWMeas.aestronglyMeasurable
        (Eventually.of_forall (fun x ↦ hD (Z x)))
    have hPot : (∫ x in Q, localScaledRadialPotential f u y x * ‖w x‖ ^ 2) ≤
        ∫ x in Q, W i j (Z x) := by
      refine integral_mono_of_nonneg (Eventually.of_forall (fun x ↦
        mul_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg u)) (hf₀ _)) (sq_nonneg _))) hWInt ?_
      filter_upwards [ae_restrict_mem hQ] with x hx using hWCompare x hx
    have hMomEq (x : Fin 3 → ℝ) : F i (Z x) =
        ‖iteratedFDeriv ℝ 1 P x‖ ^ 2 + l ^ 2 * ‖iteratedFDeriv ℝ 2 P x‖ ^ 2 +
          l ^ 4 * ‖iteratedFDeriv ℝ 3 P x‖ ^ 2 := by
      simp only [F, torusPositionLowMoment, torusPositionDerivativeSq,
        iteratedFDeriv_configuration_insertPosition L i R, P, Z, b]
    have hMInt : (∫ x in E, F i (Z x)) = T i R :=
      setIntegral_localTorusPositionProject L hE hSub (fun t ↦ F i (i.insertNth t R)) (by
        change AEStronglyMeasurable (fun x ↦ F i (Z x)) _
        simp_rw [hMomEq]
        exact ((((hP.continuous_iteratedFDeriv (by simp)).norm.pow 2).add
          (continuous_const.mul ((hP.continuous_iteratedFDeriv (by simp)).norm.pow 2))).add
          (continuous_const.mul ((hP.continuous_iteratedFDeriv (by simp)).norm.pow 2))).aestronglyMeasurable)
    let S := C₀ / l ^ 3 * T i R
    let D := Real.sqrt S
    have hS : 0 ≤ S := mul_nonneg (div_nonneg hC₀ (pow_nonneg hl.le _))
      (integral_nonneg (fun X ↦ torusPositionLowMoment_nonneg b i l (low i) _))
    have hD (x : Fin 3 → ℝ) (hx : x ∈ localClosedCube o l) : ‖fderiv ℝ P x‖ ≤ D := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      rw [Real.sq_sqrt hS]
      have h := hGrad o l hl P hP x hx
      simp_rw [← hMomEq] at h
      rwa [hMInt] at h
    have h := localCube_freezeLowWave o y hl hu hul hy hRad f hf hf₀ hSupp hfInt hfPow hPos H P
      (hH.of_le (by simp)) (hP.of_le (by simp)) (Real.sqrt_nonneg _) hD
    change (u / l ^ 3) * (∫ x in localClosedCube o l, ‖H x + P x‖ ^ 2) ≤
      A * (∫ x in localClosedCube o l, localScaledRadialPotential f u y x * ‖H x + P x‖ ^ 2) +
        B * (∫ x in localClosedCube o l, ‖fderiv ℝ H x‖ ^ 2) + 130 * (u * (D * l) ^ 2) at h
    rw [← restrict_localHalfOpenCube_eq o l] at h
    have hSplit' (x : Fin 3 → ℝ) : H x + P x = w x := (hSplit i _).symm
    have hKinEq (x : Fin 3 → ℝ) : ‖fderiv ℝ H x‖ ^ 2 = K i (Z x) := by
      rw [← norm_iteratedFDeriv_one]
      simp only [H, Z, iteratedFDeriv_configuration_insertPosition L i R, K, torusPositionDerivativeSq, b]
    have hErrEq : 130 * (u * (D * l) ^ 2) = err i R := by
      rw [mul_pow, Real.sq_sqrt hS]
      dsimp only [err, S, C]
      field_simp [hl.ne']
    simp_rw [hSplit', hKinEq, hErrEq] at h
    have hMassEq : (∫ x in Q, ‖w x‖ ^ 2) = ∫ x in q, ‖ψ (i.insertNth x R)‖ ^ 2 ∂μ :=
      setIntegral_localTorusPositionProject L hQ (hQE.trans hSub)
        (fun x ↦ ‖ψ (i.insertNth x R)‖ ^ 2) (by
          change AEStronglyMeasurable (fun x ↦ ‖w x‖ ^ 2) _
          exact (hw.continuous.norm.pow 2).aestronglyMeasurable)
    have hWEq : (∫ x in Q, W i j (Z x)) = ∫ x in q, W i j (i.insertNth x R) ∂μ :=
      setIntegral_localTorusPositionProject L hQ (hQE.trans hSub)
        (fun x ↦ W i j (i.insertNth x R)) hWMeas.aestronglyMeasurable
    have hKEq : (∫ x in Q, K i (Z x)) = ∫ x in q, K i (i.insertNth x R) ∂μ :=
      setIntegral_localTorusPositionProject L hQ (hQE.trans hSub) (fun x ↦ K i (i.insertNth x R)) (by
        change AEStronglyMeasurable (fun x ↦ K i (Z x)) _
        simp_rw [← hKinEq]
        exact ((hH.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
    rw [hMassEq, hKEq] at h
    exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hPot.trans_eq hWEq) hA) le_rfl) le_rfl)
  have hCell := localMultipleCount_integral_le_of_slices (μ := μ) x₀ hq (u / l ^ 3) A B hB
    (fun X ↦ ‖ψ X‖ ^ 2) W K err hMass hW hK hR (fun _ _ ↦ sq_nonneg _) hR₀ hSlice
  have hErrEq (i : Fin (n + 1)) : (∫ R, err i R ∂η) =
      (C * u / l) * ∫ X, if X i ∈ e then F i X else 0 ∂ν := by
    dsimp only [err, T, η, ν]
    rw [integral_const_mul, ← (localCell_setIntegral_insertNth (μ := μ) i he (F i) (hF i)).1]
  have hSum : (∑ i, ∫ R, err i R ∂η) =
      (C * u / l) * ∑ i, ∫ X, if X i ∈ e then F i X else 0 ∂ν := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ hErrEq i)
  change (u / l ^ 3) * (∫ X, (localMultipleCount q X : ℝ) * ‖ψ X‖ ^ 2 ∂ν) ≤
    A * (∑ i, ∫ X, if X i ∈ q then
      (selectedCellPartner (localCellLabels q X) i).elim 0 (fun j ↦ W i j X) else 0 ∂ν) +
    B * (∑ i, ∫ X, if X i ∈ q then K i X else 0 ∂ν) +
    (C * u / l) * ∑ i, ∫ X, if X i ∈ e then F i X else 0 ∂ν
  exact hCell.trans_eq (by rw [hSum])

end
end BoseEinstein
