import BoseEinstein.FiniteModeHusimiPOVM

/-!
# Coherent measurement with a finite exterior occupation space
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

noncomputable section

variable {E A J : Type*} [Fintype E] [Fintype A] [Fintype J]

/-- Restrict a joint occupation wave to one exterior occupation row. -/
def finiteExteriorSlice (v : EuclideanSpace ℂ (E × A)) (e : E) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 (fun a ↦ v (e, a))

omit [Fintype E] [Fintype A] in
private theorem finiteExteriorSlice_add (u v : EuclideanSpace ℂ (E × A)) (e : E) :
    finiteExteriorSlice (u + v) e = finiteExteriorSlice u e + finiteExteriorSlice v e := by
  ext a
  rfl

omit [Fintype E] [Fintype A] in
private theorem finiteExteriorSlice_smul (c : ℂ) (v : EuclideanSpace ℂ (E × A)) (e : E) :
    finiteExteriorSlice (c • v) e = c • finiteExteriorSlice v e := by
  ext a
  rfl

private theorem inner_finiteExteriorSlice (v w : EuclideanSpace ℂ (E × A)) :
    ⟪v, w⟫_ℂ = ∑ e, ⟪finiteExteriorSlice v e, finiteExteriorSlice w e⟫_ℂ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  rfl

/-- The selected-mode effect lifted through the identity on the exterior. -/
def finiteExteriorEffect (T : EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A) :
    EuclideanSpace ℂ (E × A) →ₗ[ℂ] EuclideanSpace ℂ (E × A) where
  toFun v := WithLp.toLp 2 (fun ea ↦ T (finiteExteriorSlice v ea.1) ea.2)
  map_add' u v := by
    ext ⟨e, a⟩
    change T (finiteExteriorSlice (u + v) e) a = _
    rw [finiteExteriorSlice_add, map_add]
    rfl
  map_smul' c v := by
    ext ⟨e, a⟩
    change T (finiteExteriorSlice (c • v) e) a = _
    rw [finiteExteriorSlice_smul, map_smul]
    rfl

omit [Fintype E] [Fintype A] in
theorem finiteExteriorSlice_finiteExteriorEffect
    (T : EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A) (v : EuclideanSpace ℂ (E × A)) (e : E) :
    finiteExteriorSlice (finiteExteriorEffect T v) e = T (finiteExteriorSlice v e) := rfl

omit [Fintype E] [Fintype A] in
private theorem finiteExteriorEffect_apply
    (T : EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A) (v : EuclideanSpace ℂ (E × A)) (e : E) (a : A) :
    finiteExteriorEffect T v (e, a) = T (finiteExteriorSlice v e) a := rfl

theorem inner_finiteExteriorEffect (T : EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A)
    (v w : EuclideanSpace ℂ (E × A)) :
    ⟪v, finiteExteriorEffect T w⟫_ℂ = ∑ e, ⟪finiteExteriorSlice v e, T (finiteExteriorSlice w e)⟫_ℂ := by
  rw [inner_finiteExteriorSlice]
  simp only [finiteExteriorSlice_finiteExteriorEffect]

private theorem finiteExteriorEffect_symmetric (T : EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A)
    (hT : T.IsSymmetric) : (finiteExteriorEffect (E := E) T).IsSymmetric := by
  intro u v
  rw [inner_finiteExteriorSlice (finiteExteriorEffect T u) v, inner_finiteExteriorEffect]
  simp only [finiteExteriorSlice_finiteExteriorEffect]
  exact Finset.sum_congr rfl (fun e _ ↦ hT (finiteExteriorSlice u e) (finiteExteriorSlice v e))

private theorem finiteExteriorEffect_nonneg (T : EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A)
    (hT : ∀ v, 0 ≤ (⟪v, T v⟫_ℂ).re) (v : EuclideanSpace ℂ (E × A)) :
    0 ≤ (⟪v, finiteExteriorEffect T v⟫_ℂ).re := by
  rw [inner_finiteExteriorEffect, Complex.re_sum]
  exact Finset.sum_nonneg (fun e _ ↦ hT (finiteExteriorSlice v e))

omit [Fintype E] [Fintype A] in
private theorem sum_finiteExteriorEffect {X : Type*} [Fintype X]
    (T : X → EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A)
    (hT : ∑ x, T x = LinearMap.id) :
    (∑ x, finiteExteriorEffect (E := E) (T x)) = LinearMap.id := by
  ext v ⟨e, a⟩
  change (∑ x, finiteExteriorEffect (T x)) v (e, a) = v (e, a)
  have h := congrArg (fun (T : EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A) ↦
    T (finiteExteriorSlice v e) a) hT
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply] at h ⊢
  change (∑ x, finiteExteriorEffect (T x) v (e, a)) = _
  simp only [finiteExteriorEffect_apply]
  exact h

variable {X I K : Type*} [Fintype X] [Fintype I] [Fintype K]
  [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Quantum data processing for a finite readout of the selected coherent
measurement on a joint occupation state. The outcome integrates the
coherent diagonal over every exterior occupation row. The bound uses
the spectral weights of the joint states before the exterior is erased. -/
theorem finiteExteriorHusimi_partition_relativeEntropy_le
    (n : A → J → ℕ) (hn : Function.Injective n) {D : (J → ℂ) → X} (hD : Measurable D)
    (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ (E × A)))
    (f : OrthonormalBasis K ℂ (EuclideanSpace ℂ (E × A)))
    (r : I → ℝ) (s : K → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∀ k, 0 < s k) :
    let p x := ∑ i, r i * ∑ a : E, ∫ z in D ⁻¹' {x}, ‖finiteHusimiAmplitude n (finiteExteriorSlice (e i) a) z‖ ^ 2
    let q x := ∑ k, s k * ∑ a : E, ∫ z in D ⁻¹' {x}, ‖finiteHusimiAmplitude n (finiteExteriorSlice (f k) a) z‖ ^ 2
    (∑ x, p x * (Real.log (p x) - Real.log (q x))) ≤
      ∑ ik : I × K, r ik.1 * Complex.normSq ⟪f ik.2, e ik.1⟫_ℂ *
        (Real.log (r ik.1) - Real.log (s ik.2)) := by
  let T (x : X) := finiteHusimiSetEffect n (D ⁻¹' {x})
  have h := finitePOVM_relativeEntropy_le (H := EuclideanSpace ℂ (E × A))
    (fun x ↦ finiteExteriorEffect (E := E) (T x))
    (sum_finiteExteriorEffect T (sum_finiteHusimiPartitionEffects n hn hD))
    (fun x v ↦ finiteExteriorEffect_nonneg (T x) (finiteHusimiSetEffect_nonneg n (D ⁻¹' {x})) v)
    (fun x v w ↦ finiteExteriorEffect_symmetric (T x) (finiteHusimiSetEffect_symmetric n (D ⁻¹' {x})) v w)
    e f r s hr hs
  simpa only [finitePOVMWeight, inner_finiteExteriorEffect, Complex.re_sum, T,
    finiteHusimiSetEffect_probability] using h

end
end BoseEinstein
