import BoseEinstein.CanonicalSelectedHusimiEntropy
import BoseEinstein.HilbertSumEffects

/-!
# The actual canonical selected-mode coherent POVM
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

open private selectedModeCounts_val_injective from BoseEinstein.CanonicalSelectedHusimi
open private selectedHusimiSlice_overlap hasSum_selectedHusimiSlice_norm_sq
  from BoseEinstein.CanonicalSelectedHusimiEntropy
open private finitePOVMObservable_apply from BoseEinstein.LocalQuantumMeasurementEntropyPOVM
open private integrable_finiteHusimiAmplitude_norm_sq from BoseEinstein.FiniteModeHusimiEntropy

private abbrev SelectedHusimiRows (b : Box) (S : Finset Mode) :=
  lp (fun _ : Mode →₀ ℕ ↦ EuclideanSpace ℂ (SelectedModeCounts b.particles S)) 2

private def selectedHusimiRowsIsometry (b : Box) (S : Finset Mode) :
    BosonicL2 b →ₗᵢ[ℂ] SelectedHusimiRows b S where
  toFun ψ := ⟨selectedHusimiSlice b S ψ, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (hasSum_selectedHusimiSlice_norm_sq b S ψ).summable)⟩
  map_add' ψ φ := by
    ext e a
    exact inner_add_right _ _ _
  map_smul' c ψ := by
    ext e a
    exact inner_smul_right _ _ _
  norm_map' ψ := by
    let f : SelectedHusimiRows b S := ⟨selectedHusimiSlice b S ψ, memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (hasSum_selectedHusimiSlice_norm_sq b S ψ).summable)⟩
    change ‖f‖ = ‖ψ‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact (hilbertSum_hasSum_norm_sq f).unique (hasSum_selectedHusimiSlice_norm_sq b S ψ)

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

private abbrev canonicalHusimiCounts (b : Box) (S : Finset Mode)
    (a : SelectedModeCounts b.particles S) (j : S) : ℕ := a j

private theorem norm_finiteHusimiPartitionEffect_apply_le {A J : Type*} [Fintype A] [Fintype J]
    (n : A → J → ℕ) (hn : Function.Injective n) {D : (J → ℂ) → X} (hD : Measurable D)
    (x : X) (v : EuclideanSpace ℂ A) :
    ‖finiteHusimiSetEffect n (D ⁻¹' {x}) v‖ ≤ ‖v‖ := by
  classical
  let T (y : X) := finiteHusimiSetEffect n (D ⁻¹' {y})
  let z (y : X) : ℝ := if y = x then 1 else 0
  have h := norm_sq_finitePOVMObservable_le T (sum_finiteHusimiPartitionEffects n hn hD)
    (fun y ↦ finiteHusimiSetEffect_nonneg n (D ⁻¹' {y}))
    (fun y u w ↦ finiteHusimiSetEffect_symmetric n (D ⁻¹' {y}) u w) z v
  have hObs : finitePOVMObservable T z v = T x v := by
    rw [finitePOVMObservable_apply]
    simp [z]
  have hDiag : (∑ y, z y ^ 2 * (⟪v, T y v⟫_ℂ).re) = (⟪v, T x v⟫_ℂ).re := by
    simp [z]
  rw [hObs, hDiag] at h
  have hSum : ∑ y, T y v = v := by
    rw [← LinearMap.sum_apply, show ∑ y, T y = LinearMap.id from sum_finiteHusimiPartitionEffects n hn hD]
    rfl
  have hd (y : X) := finiteHusimiSetEffect_nonneg n (D ⁻¹' {y}) v
  have hDg := Finset.single_le_sum (fun y (_ : y ∈ Finset.univ) ↦ hd y) (Finset.mem_univ x)
  have hDiag' : (∑ y, (⟪v, T y v⟫_ℂ).re) = ‖v‖ ^ 2 := by
    have hNorm : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [← Complex.re_sum, ← inner_sum, hSum, hNorm]
  change (⟪v, T x v⟫_ℂ).re ≤ (∑ y, (⟪v, T y v⟫_ℂ).re) at hDg
  rw [hDiag'] at hDg
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h.trans hDg)

private def selectedHusimiFinitePartitionEffect (b : Box) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) :
    EuclideanSpace ℂ (SelectedModeCounts b.particles S) →L[ℂ] EuclideanSpace ℂ (SelectedModeCounts b.particles S) :=
  (finiteHusimiSetEffect (canonicalHusimiCounts b S) (D ⁻¹' {x})).mkContinuous 1 (by
    intro v
    rw [one_mul]
    exact norm_finiteHusimiPartitionEffect_apply_le _ selectedModeCounts_val_injective hD x v)

private theorem norm_selectedHusimiFinitePartitionEffect_le (b : Box) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) :
    ‖selectedHusimiFinitePartitionEffect b S hD x‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

private def selectedHusimiExteriorPartitionEffect (b : Box) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) :
    SelectedHusimiRows b S →L[ℂ] SelectedHusimiRows b S :=
  hilbertSumEffect (fun _ ↦ selectedHusimiFinitePartitionEffect b S hD x) zero_le_one
    (fun _ ↦ norm_selectedHusimiFinitePartitionEffect_le b S hD x)

/-- Lift a finite readout of the selected Husimi law through the exterior
occupation and compress it to the actual fixed-number sector. -/
def selectedHusimiPartitionEffect (b : Box) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) : BosonicL2 b →L[ℂ] BosonicL2 b :=
  let V := (selectedHusimiRowsIsometry b S).toContinuousLinearMap
  V.adjoint.comp ((selectedHusimiExteriorPartitionEffect b S hD x).comp V)

theorem norm_selectedHusimiPartitionEffect_le (b : Box) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) :
    ‖selectedHusimiPartitionEffect b S hD x‖ ≤ 1 := by
  let V := (selectedHusimiRowsIsometry b S).toContinuousLinearMap
  let T := selectedHusimiExteriorPartitionEffect b S hD x
  have hT : ‖T‖ ≤ 1 := norm_hilbertSumEffect_le _ _ _
  change ‖V.adjoint.comp (T.comp V)‖ ≤ 1
  have hV : ‖V‖ ≤ 1 := (selectedHusimiRowsIsometry b S).norm_toContinuousLinearMap_le
  have hA : ‖V.adjoint‖ ≤ 1 := (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint V).le.trans hV
  calc
    _ ≤ ‖V.adjoint‖ * ‖T.comp V‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (1 * 1) := mul_le_mul hA ((ContinuousLinearMap.opNorm_comp_le T V).trans
      (mul_le_mul hT hV (norm_nonneg V) zero_le_one)) (norm_nonneg (T.comp V)) zero_le_one
    _ = 1 := by norm_num

theorem selectedHusimiPartitionEffect_isSymmetric (b : Box) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) :
    (selectedHusimiPartitionEffect b S hD x).toLinearMap.IsSymmetric := by
  let V := (selectedHusimiRowsIsometry b S).toContinuousLinearMap
  let T := selectedHusimiExteriorPartitionEffect b S hD x
  have hT : T.toLinearMap.IsSymmetric := hilbertSumEffect_isSymmetric _ _ _ (fun _ ↦
    finiteHusimiSetEffect_symmetric _ _)
  intro ψ φ
  change ⟪V.adjoint (T (V ψ)), φ⟫_ℂ = ⟪ψ, V.adjoint (T (V φ))⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  exact hT (V ψ) (V φ)

/-- The operator's diagonal recovers the exact selected-mode outcome mass
of the physical wave function, summed over every exterior occupation. -/
theorem selectedHusimiPartitionEffect_probability (b : Box) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) (ψ : BosonicL2 b) :
    (⟪ψ, selectedHusimiPartitionEffect b S hD x ψ⟫_ℂ).re =
      (∫⁻ z in D ⁻¹' {x}, selectedHusimiVectorDensity b S ψ z).toReal := by
  let V := (selectedHusimiRowsIsometry b S).toContinuousLinearMap
  let T := selectedHusimiExteriorPartitionEffect b S hD x
  change (⟪ψ, V.adjoint (T (V ψ))⟫_ℂ).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change _ = (∫⁻ z in D ⁻¹' {x}, ∑' e : Mode →₀ ℕ, ENNReal.ofReal (‖⟪selectedHusimiAnalyzer b S e z, ψ⟫_ℂ‖ ^ 2)).toReal
  simp_rw [← selectedHusimiSlice_overlap]
  have hMeas (e : Mode →₀ ℕ) : Measurable (fun z ↦ ENNReal.ofReal
      (‖finiteHusimiAmplitude (canonicalHusimiCounts b S) (selectedHusimiSlice b S ψ e) z‖ ^ 2)) :=
    ((continuous_finiteHusimiAmplitude _ _).norm.pow 2).measurable.ennreal_ofReal
  rw [lintegral_tsum (fun e ↦ (hMeas e).aemeasurable)]
  have hRow (e : Mode →₀ ℕ) : (∫⁻ z in D ⁻¹' {x},
      ENNReal.ofReal (‖finiteHusimiAmplitude (canonicalHusimiCounts b S) (selectedHusimiSlice b S ψ e) z‖ ^ 2)) =
      ENNReal.ofReal (∫ z in D ⁻¹' {x},
        ‖finiteHusimiAmplitude (canonicalHusimiCounts b S) (selectedHusimiSlice b S ψ e) z‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_finiteHusimiAmplitude_norm_sq _ selectedModeCounts_val_injective _).integrableOn
      (Eventually.of_forall (fun _ ↦ sq_nonneg _))]
  simp_rw [hRow]
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ ↦ sq_nonneg _))]
  rw [show (⟪V ψ, T (V ψ)⟫_ℂ).re =
      ∑' e, (⟪selectedHusimiSlice b S ψ e, selectedHusimiFinitePartitionEffect b S hD x
        (selectedHusimiSlice b S ψ e)⟫_ℂ).re from hilbertSumEffect_inner_re _ _ _ _]
  exact tsum_congr (fun e ↦ finiteHusimiSetEffect_probability _ _ _)

theorem selectedHusimiPartitionEffect_nonneg (b : Box) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) (ψ : BosonicL2 b) :
    0 ≤ (⟪ψ, selectedHusimiPartitionEffect b S hD x ψ⟫_ℂ).re := by
  rw [selectedHusimiPartitionEffect_probability]
  exact ENNReal.toReal_nonneg

theorem sum_selectedHusimiPartitionEffect (b : Box) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) :
    (∑ x, (selectedHusimiPartitionEffect b S hD x).toLinearMap) = LinearMap.id := by
  let V := (selectedHusimiRowsIsometry b S).toContinuousLinearMap
  let T (x : X) := selectedHusimiExteriorPartitionEffect b S hD x
  have hSum : ∑ x, (T x).toLinearMap = LinearMap.id :=
    hilbertSumEffect_partition (fun x _ ↦ selectedHusimiFinitePartitionEffect b S hD x) zero_le_one
      (fun x _ ↦ norm_selectedHusimiFinitePartitionEffect_le b S hD x)
      (fun _ ↦ sum_finiteHusimiPartitionEffects _ selectedModeCounts_val_injective hD)
  apply LinearMap.ext
  intro ψ
  have h := congrArg (fun A : SelectedHusimiRows b S →ₗ[ℂ] SelectedHusimiRows b S ↦ A (V ψ)) hSum
  simp only [LinearMap.sum_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe] at h ⊢
  change (∑ x, V.adjoint (T x (V ψ))) = ψ
  rw [← map_sum, h]
  have hV := congrArg (fun A : BosonicL2 b →L[ℂ] BosonicL2 b ↦ A ψ)
    (LinearIsometry.adjoint_comp_self (selectedHusimiRowsIsometry b S))
  exact hV

end
end BoseEinstein
