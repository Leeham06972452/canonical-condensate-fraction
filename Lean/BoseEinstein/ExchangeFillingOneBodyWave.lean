import BoseEinstein.BoundedRealMultiplication
import BoseEinstein.LocalExchangeChartSwap
import BoseEinstein.LocalExchangeChartSmooth

/-!
# The chart rotation on the actual two-torus one-particle space

Transport across the common chart is measure preserving. Multiplication
by the cosine and the signed sine of the angle gives the one-particle
rotation on the disjoint union of the two tori.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private abbrev wavePull (S : X → X) (hS : MeasurePreserving S μ μ) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ S hS

private theorem wavePull_ae (S : X → X) (hS : MeasurePreserving S μ μ) (u : Lp ℂ 2 μ) :
    wavePull S hS u =ᵐ[μ] fun x ↦ u (S x) :=
  Lp.coeFn_compMeasurePreserving u hS

private theorem wavePull_selfAdjoint (S : X → X) (hS : MeasurePreserving S μ μ)
    (hInv : Function.Involutive S) : IsSelfAdjoint (wavePull S hS).toContinuousLinearMap := by
  have hTwice (u : Lp ℂ 2 μ) : wavePull S hS (wavePull S hS u) = u := by
    apply Lp.ext
    filter_upwards [wavePull_ae S hS (wavePull S hS u), hS.quasiMeasurePreserving.ae (wavePull_ae S hS u)]
      with x hp hq
    change wavePull S hS u (S x) = u (S (S x)) at hq
    rw [hp, hq, hInv]
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪wavePull S hS u, v⟫_ℂ = ⟪u, wavePull S hS v⟫_ℂ
  calc
    _ = ⟪wavePull S hS u, wavePull S hS (wavePull S hS v)⟫_ℂ :=
      congrArg (fun w ↦ ⟪wavePull S hS u, w⟫_ℂ) (hTwice v).symm
    _ = _ := LinearIsometry.inner_map_map _ _ _

private theorem wavePull_odd_mul (S : X → X) (hS : MeasurePreserving S μ μ) (d : X → ℝ)
    (hd : MemLp (fun x ↦ (d x : ℂ)) ∞ μ) (hOdd : ∀ x, d (S x) = -d x) :
    (wavePull S hS).toContinuousLinearMap.comp (boundedRealMultiplication d hd) =
      -(boundedRealMultiplication d hd).comp (wavePull S hS).toContinuousLinearMap := by
  ext u : 1
  apply Lp.ext
  filter_upwards [wavePull_ae S hS (boundedRealMultiplication d hd u),
    hS.quasiMeasurePreserving.ae (boundedRealMultiplication_ae d hd u),
    Lp.coeFn_neg ((boundedRealMultiplication d hd) (wavePull S hS u)),
    boundedRealMultiplication_ae d hd (wavePull S hS u), wavePull_ae S hS u]
    with x hp hq hn hm hu
  change boundedRealMultiplication d hd u (S x) = (d (S x) : ℂ) * u (S x) at hq
  change wavePull S hS (boundedRealMultiplication d hd u) x =
    (-(boundedRealMultiplication d hd (wavePull S hS u))) x
  rw [hp, hq, hn]
  change (d (S x) : ℂ) * u (S x) = -(boundedRealMultiplication d hd (wavePull S hS u) x)
  rw [hm, hu, hOdd, Complex.ofReal_neg, neg_mul]

private def twoCycleRotationMap (S : X → X) (hS : MeasurePreserving S μ μ) (c d : X → ℝ)
    (hc : MemLp (fun x ↦ (c x : ℂ)) ∞ μ) (hd : MemLp (fun x ↦ (d x : ℂ)) ∞ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  boundedRealMultiplication c hc + (boundedRealMultiplication d hd).comp
    (wavePull S hS).toContinuousLinearMap

private theorem twoCycleRotationMap_ae (S : X → X) (hS : MeasurePreserving S μ μ) (c d : X → ℝ)
    (hc : MemLp (fun x ↦ (c x : ℂ)) ∞ μ) (hd : MemLp (fun x ↦ (d x : ℂ)) ∞ μ) (u : Lp ℂ 2 μ) :
    twoCycleRotationMap S hS c d hc hd u =ᵐ[μ] fun x ↦ (c x : ℂ) * u x + (d x : ℂ) * u (S x) := by
  unfold twoCycleRotationMap
  change boundedRealMultiplication c hc u + boundedRealMultiplication d hd (wavePull S hS u) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (boundedRealMultiplication c hc u)
    (boundedRealMultiplication d hd (wavePull S hS u)), boundedRealMultiplication_ae c hc u,
    boundedRealMultiplication_ae d hd (wavePull S hS u), wavePull_ae S hS u] with x h hp hm hu
  rw [h]
  change boundedRealMultiplication c hc u x + boundedRealMultiplication d hd (wavePull S hS u) x = _
  rw [hp, hm, hu]

private theorem twoCycleRotationMap_adjoint (S : X → X) (hS : MeasurePreserving S μ μ)
    (hInv : Function.Involutive S) (c d : X → ℝ) (hc : MemLp (fun x ↦ (c x : ℂ)) ∞ μ)
    (hd : MemLp (fun x ↦ (d x : ℂ)) ∞ μ) (hOdd : ∀ x, d (S x) = -d x) :
    (twoCycleRotationMap S hS c d hc hd).adjoint = boundedRealMultiplication c hc -
      (boundedRealMultiplication d hd).comp (wavePull S hS).toContinuousLinearMap := by
  rw [twoCycleRotationMap, map_add, ContinuousLinearMap.adjoint_comp,
    (isSelfAdjoint_boundedRealMultiplication _ hc).adjoint_eq,
    (isSelfAdjoint_boundedRealMultiplication _ hd).adjoint_eq, (wavePull_selfAdjoint S hS hInv).adjoint_eq,
    wavePull_odd_mul S hS d hd hOdd, sub_eq_add_neg]

private theorem twoCycleRotationMap_adjoint_apply_ae (S : X → X) (hS : MeasurePreserving S μ μ)
    (hInv : Function.Involutive S) (c d : X → ℝ) (hc : MemLp (fun x ↦ (c x : ℂ)) ∞ μ)
    (hd : MemLp (fun x ↦ (d x : ℂ)) ∞ μ) (hOdd : ∀ x, d (S x) = -d x) (u : Lp ℂ 2 μ) :
    (twoCycleRotationMap S hS c d hc hd).adjoint u =ᵐ[μ] fun x ↦
      (c x : ℂ) * u x - (d x : ℂ) * u (S x) := by
  rw [twoCycleRotationMap_adjoint S hS hInv c d hc hd hOdd]
  change boundedRealMultiplication c hc u - boundedRealMultiplication d hd (wavePull S hS u) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub (boundedRealMultiplication c hc u)
    (boundedRealMultiplication d hd (wavePull S hS u)), boundedRealMultiplication_ae c hc u,
    boundedRealMultiplication_ae d hd (wavePull S hS u), wavePull_ae S hS u] with x h hp hm hu
  rw [h]
  change boundedRealMultiplication c hc u x - boundedRealMultiplication d hd (wavePull S hS u) x = _
  rw [hp, hm, hu]

private def twoCycleRotation (S : X → X) (hS : MeasurePreserving S μ μ) (hInv : Function.Involutive S)
    (c d : X → ℝ) (hc : MemLp (fun x ↦ (c x : ℂ)) ∞ μ) (hd : MemLp (fun x ↦ (d x : ℂ)) ∞ μ)
    (hEven : ∀ x, c (S x) = c x) (hOdd : ∀ x, d (S x) = -d x)
    (hUnit : ∀ x, c x ^ 2 + d x ^ 2 = 1) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap := (twoCycleRotationMap S hS c d hc hd).toLinearMap
  norm_map' u := by
    let U := twoCycleRotationMap S hS c d hc hd
    change ‖U u‖ = ‖u‖
    have hInverse : U.adjoint (U u) = u := by
      apply Lp.ext
      have hOut := twoCycleRotationMap_ae S hS c d hc hd u
      have hAdj := twoCycleRotationMap_adjoint_apply_ae S hS hInv c d hc hd hOdd (U u)
      filter_upwards [hOut, hS.quasiMeasurePreserving.ae hOut, hAdj] with x h hx hA
      change U u (S x) = (c (S x) : ℂ) * u (S x) + (d (S x) : ℂ) * u (S (S x)) at hx
      change U.adjoint (U u) x = (c x : ℂ) * U u x - (d x : ℂ) * U u (S x) at hA
      have hUnit' : (c x : ℂ) ^ 2 + (d x : ℂ) ^ 2 = 1 := by exact_mod_cast hUnit x
      rw [hA, h, hx, hEven, hOdd, Complex.ofReal_neg, hInv]
      linear_combination u x * hUnit'
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← U.adjoint_inner_right, hInverse]

private def exchangeOneBodyCosine (L M : SideLength) (o : Torus L) (p : Torus M)
    (φ : (Fin 3 → ℝ) → ℝ) : Torus L ⊕ Torus M → ℝ :=
  Sum.elim (Real.cos ∘ localExchangeAngle L o φ) (Real.cos ∘ localExchangeAngle M p φ)

private def exchangeOneBodySignedSine (L M : SideLength) (o : Torus L) (p : Torus M)
    (φ : (Fin 3 → ℝ) → ℝ) : Torus L ⊕ Torus M → ℝ :=
  Sum.elim (Real.sin ∘ localExchangeAngle L o φ) (fun x ↦ -Real.sin (localExchangeAngle M p φ x))

private theorem exchangeOneBodyAngle_measurable (L : SideLength) (o : Torus L)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : Measurable φ) : Measurable (localExchangeAngle L o φ) :=
  hφ.comp (measurePreserving_localExchangeLift L o).measurable

private theorem exchangeOneBodyCoefficients (L M : SideLength) (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hsupp : Function.support φ ⊆ localHalfOpenCube 0 H) :
    let c := exchangeOneBodyCosine L M o p φ
    let d := exchangeOneBodySignedSine L M o p φ
    Measurable c ∧ Measurable d ∧
      (∀ x, c (localExchangeSwap L M o p H x) = c x) ∧
      (∀ x, d (localExchangeSwap L M o p H x) = -d x) ∧
      ∀ x, c x ^ 2 + d x ^ 2 = 1 := by
  intro c d
  have hAngleL := exchangeOneBodyAngle_measurable L o hφ
  have hAngleM := exchangeOneBodyAngle_measurable M p hφ
  have hc : Measurable c := (Real.continuous_cos.measurable.comp hAngleL).sumElim
    (Real.continuous_cos.measurable.comp hAngleM)
  have hd : Measurable d := (Real.continuous_sin.measurable.comp hAngleL).sumElim
    (Real.continuous_sin.measurable.comp hAngleM).neg
  refine ⟨hc, hd, ?_, ?_, ?_⟩
  · intro x
    cases x with
    | inl x =>
      by_cases hx : x ∈ localExchangeCell L o H
      · rw [localExchangeSwap_inl_of_mem L M o p hx]
        change Real.cos (localExchangeAngle M p φ (localExchangeTransport L M o p x)) = _
        rw [localExchangeAngle_transport L M o p φ hM hx]
        rfl
      · rw [localExchangeSwap_inl_of_notMem L M o p hx]
    | inr x =>
      by_cases hx : x ∈ localExchangeCell M p H
      · rw [localExchangeSwap_inr_of_mem L M o p hx]
        change Real.cos (localExchangeAngle L o φ (localExchangeTransport M L p o x)) = _
        rw [localExchangeAngle_transport M L p o φ hL hx]
        rfl
      · rw [localExchangeSwap_inr_of_notMem L M o p hx]
  · intro x
    cases x with
    | inl x =>
      by_cases hx : x ∈ localExchangeCell L o H
      · rw [localExchangeSwap_inl_of_mem L M o p hx]
        change -Real.sin (localExchangeAngle M p φ (localExchangeTransport L M o p x)) = _
        rw [localExchangeAngle_transport L M o p φ hM hx]
        rfl
      · rw [localExchangeSwap_inl_of_notMem L M o p hx]
        have hZero : localExchangeAngle L o φ x = 0 := not_not.mp (fun hn ↦ hx (hsupp hn))
        change Real.sin (localExchangeAngle L o φ x) = -Real.sin (localExchangeAngle L o φ x)
        simp [hZero]
    | inr x =>
      by_cases hx : x ∈ localExchangeCell M p H
      · rw [localExchangeSwap_inr_of_mem L M o p hx]
        change Real.sin (localExchangeAngle L o φ (localExchangeTransport M L p o x)) = -(-Real.sin _)
        rw [localExchangeAngle_transport M L p o φ hL hx, neg_neg]
      · rw [localExchangeSwap_inr_of_notMem L M o p hx]
        have hZero : localExchangeAngle M p φ x = 0 := not_not.mp (fun hn ↦ hx (hsupp hn))
        change -Real.sin (localExchangeAngle M p φ x) = -(-Real.sin (localExchangeAngle M p φ x))
        simp [hZero]
  · intro x
    cases x with
    | inl x => exact Real.cos_sq_add_sin_sq _
    | inr x =>
      change Real.cos (localExchangeAngle M p φ x) ^ 2 + (-Real.sin (localExchangeAngle M p φ x)) ^ 2 = 1
      rw [neg_sq, Real.cos_sq_add_sin_sq]

/-- The one-body exchange rotation is an isometry on the physical and
auxiliary one-particle spaces, with torus volumes preserved by the chart. -/
def exchangeFillingOneBodyRotation (L M : SideLength) (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hsupp : Function.support φ ⊆ localHalfOpenCube 0 H) :
    Lp ℂ 2 (localExchangeSumVolume L M) →ₗᵢ[ℂ] Lp ℂ 2 (localExchangeSumVolume L M) := by
  let c := exchangeOneBodyCosine L M o p φ
  let d := exchangeOneBodySignedSine L M o p φ
  have hCoefficients := exchangeOneBodyCoefficients L M o p hL hM φ hφ hsupp
  have hc := hCoefficients.1
  have hd := hCoefficients.2.1
  have hcLp : MemLp (fun x ↦ (c x : ℂ)) ∞ (localExchangeSumVolume L M) :=
    memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hc).aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        cases x <;> exact Real.abs_cos_le_one _)
  have hdLp : MemLp (fun x ↦ (d x : ℂ)) ∞ (localExchangeSumVolume L M) :=
    memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hd).aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        cases x with
        | inl x => exact Real.abs_sin_le_one _
        | inr x => change |(-Real.sin _)| ≤ 1; rw [abs_neg]; exact Real.abs_sin_le_one _)
  exact twoCycleRotation (localExchangeSwap L M o p H) (measurePreserving_localExchangeSwap L M o p hL hM)
    (localExchangeSwap_involutive L M o p hL hM) c d hcLp hdLp hCoefficients.2.2.1
    hCoefficients.2.2.2.1 hCoefficients.2.2.2.2

/-- The native chart isometry acts by the pointwise rotation and leaves
the exterior of the common chart unchanged. -/
theorem exchangeFillingOneBodyRotation_ae (L M : SideLength) (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hsupp : Function.support φ ⊆ localHalfOpenCube 0 H)
    (u : Lp ℂ 2 (localExchangeSumVolume L M)) :
    exchangeFillingOneBodyRotation L M o p hL hM φ hφ hsupp u =ᵐ[localExchangeSumVolume L M]
      fun z ↦ (exchangeOneBodyCosine L M o p φ z : ℂ) * u z +
        (exchangeOneBodySignedSine L M o p φ z : ℂ) * u (localExchangeSwap L M o p H z) :=
  twoCycleRotationMap_ae _ _ _ _ _ _ u

end
end BoseEinstein
