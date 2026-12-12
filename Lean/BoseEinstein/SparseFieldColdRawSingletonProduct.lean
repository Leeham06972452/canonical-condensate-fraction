import BoseEinstein.SparseFieldColdSingletonPairing
import BoseEinstein.SparseFieldSignedCut
import BoseEinstein.SparseFieldColdGaussianTest

/-! The raw attractive singleton integral in real and nonnegative coordinates. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal

open private exists_bound_attractiveKernel from BoseEinstein.SparseFieldColdSingletonPairing
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

/-- A singleton wave tests the two endpoints incident to the removed
particle, while the attractive bath kernel connects the other endpoints. -/
def coldAttractiveSingletonKernelTest (b : Box) (m : ℕ) (v : Interaction) (s : ℝ)
    (f : Torus b.side → ℝ) (g : Torus b.side → ℂ) (p : LabelledEndpoints (b.withParticles (m + 1))) : ℂ :=
  let q := splitLoopEndpoints (b.withParticles (m + 1)) (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1)) p
  ((staticFieldEndpointKernel (b.withParticles m) v s f s q.1).toReal : ℂ) *
    (g (q.2.1 0) * conj (g (q.2.2 0)))

private theorem staticFieldEndpointKernel_attractive_ne_top
    (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (p : LabelledEndpoints b) :
    staticFieldEndpointKernel b v t f t p ≠ ∞ := by
  have hw₀ : ∀ x, 0 ≤ C - f x := fun x ↦ sub_nonneg.mpr (hfC x)
  obtain ⟨M, hM, hBound⟩ := exists_wholePeriodInteractingFieldKernel_bound_of_repulsive b v ht hw₀
  rw [wholePeriodInteractingFieldKernel_attractive_eq_complement b v t hf hf₀ hfC]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((lt_of_le_of_lt (hBound p) hM.lt_top).ne)

set_option maxHeartbeats 700000 in
private theorem measurable_freeTorusHeatKernel_column (L : SideLength) (l : ℝ) (x : Torus L) :
    Measurable (fun y : Torus L ↦ freeTorusHeatKernel L l x y) := by
  let K (p : Torus L × Torus L) := freeTorusHeatKernel L l p.1 p.2
  have h : Measurable K := measurable_freeTorusHeatKernel L l
  have hp : Measurable (fun y : Torus L ↦ (x, y)) := measurable_const.prodMk measurable_id
  have hm := h.comp hp
  exact hm

set_option maxHeartbeats 3200000 in
/-- With a free packet at the marked cut, the real part of the singleton
trace is exactly the physical mixed path integral over closing permutations. -/
theorem ofReal_integral_coldAttractiveSingletonKernelTest_eq
    (b : Box) (m : ℕ) (v : Interaction) (T : Temperature)
    {l : ℝ} (hl : 0 < l) (hShort : l < T.val⁻¹ / 2)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (x : Torus b.side) :
    let B := b.withParticles (m + 1)
    let A := b.withParticles m
    let split : Fin m ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
    let E := splitLoopEndpoints B split
    let j := split (.inr 0)
    let g (y : Torus b.side) := ((freeTorusHeatKernel b.side l x y).toReal : ℂ)
    ENNReal.ofReal ((∫ p : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B v (T.val⁻¹ - (l + l)) f p : ℂ) *
        coldAttractiveSingletonKernelTest b m v (l + l) f g p ∂EndpointVolume B).re) =
      ENNReal.ofReal ((B.particles.factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin B.particles), ∫⁻ e,
          wholePeriodInteractingFieldKernel A v (l + l) (fun y ↦ -f y) (E e).1 *
            freeTorusHeatKernel b.side l (e.1 j) x * freeTorusHeatKernel b.side l x (e.2 j) *
            wholePeriodInteractingFieldKernel B v (T.val⁻¹ - 2 * l) (fun y ↦ -f y)
              (e.1, relabelConfiguration B σ e.2) ∂EndpointVolume B := by
  intro B A split E j g
  let M := EndpointVolume B
  let s := l + l
  let t := T.val⁻¹ - s
  let K := staticFieldEndpointKernel A v s f s
  let L := staticFieldEndpointKernel B v t f t
  let P := Equiv.Perm (Fin B.particles)
  let G (y : Torus b.side) := freeTorusHeatKernel b.side l x y
  let U (p : LabelledEndpoints B) := symmetrizedAttractiveKernel B v t f p
  let d := ENNReal.ofReal ((B.particles.factorial : ℝ)⁻¹)
  let Q (p : LabelledEndpoints B) := (K (E p).1).toReal * ((G (p.1 j)).toReal * (G (p.2 j)).toReal)
  let J (σ : P) (p : LabelledEndpoints B) :=
    K (E p).1 * G (p.1 j) * G (p.2 j) * L (p.1, relabelConfiguration B σ p.2)
  let R (p : LabelledEndpoints B) := U p * Q p
  have ht : 0 < t := by dsimp only [s, t]; linarith only [hShort]
  have hs : 0 < s := add_pos hl hl
  have hGm : Measurable G := measurable_freeTorusHeatKernel_column b.side l x
  have hG₁ : Measurable (fun p : LabelledEndpoints B ↦ G (p.1 j)) :=
    hGm.comp ((measurable_pi_apply j).comp measurable_fst)
  have hG₂ : Measurable (fun p : LabelledEndpoints B ↦ G (p.2 j)) :=
    hGm.comp ((measurable_pi_apply j).comp measurable_snd)
  have hKm : Measurable K := by
    change Measurable (staticFieldEndpointKernel A v s f s)
    rw [← wholePeriodInteractingFieldKernel_neg_eq_attractive]
    exact measurable_wholePeriodInteractingFieldKernel A v hf.neg s
  have hLm : Measurable L := by
    change Measurable (staticFieldEndpointKernel B v t f t)
    rw [← wholePeriodInteractingFieldKernel_neg_eq_attractive]
    exact measurable_wholePeriodInteractingFieldKernel B v hf.neg t
  have hK' : Measurable (fun p : LabelledEndpoints B ↦ K (E p).1) :=
    hKm.comp E.measurable.fst
  have hJ (σ : P) : Measurable (J σ) :=
    (((hK'.mul hG₁).mul hG₂).mul
      (hLm.comp (measurable_fst.prodMk ((relabelConfiguration B σ).measurable.comp measurable_snd))))
  have hUm : Measurable U := measurable_symmetrizedAttractiveKernel B v t hf hf₀ hfC
  have hR : Measurable R := hUm.mul (hK'.ennreal_toReal.mul (hG₁.ennreal_toReal.mul hG₂.ennreal_toReal))
  have hU₀ (p : LabelledEndpoints B) : 0 ≤ U p := symmetrizedAttractiveKernel_nonneg B v t f p
  have hR₀ (p : LabelledEndpoints B) : 0 ≤ R p :=
    mul_nonneg (hU₀ p) (mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  obtain ⟨M₀, hM₀, hUbound⟩ := symmetrizedAttractiveKernel_bounded B v ht hf hf₀ hfC
  obtain ⟨M₁, hM₁, hKbound⟩ := exists_bound_attractiveKernel A v hs hf hf₀ hfC
  obtain ⟨M₂, hM₂, hGbound⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hl
  have hKb (p : LabelledEndpoints A) : (K p).toReal ≤ M₁ := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg] using hKbound p
  have hGb (y : Torus b.side) : (G y).toReal ≤ M₂.toReal := ENNReal.toReal_mono hM₂ (hGbound x y)
  have hRInt : Integrable R M := Integrable.of_bound hR.aestronglyMeasurable
    (M₀ * (M₁ * (M₂.toReal * M₂.toReal))) (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (hR₀ p)]
      dsimp only [R, Q]
      have hProd := mul_le_mul (hGb (p.1 j)) (hGb (p.2 j)) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      have hBath := mul_le_mul (hKb (E p).1) hProd (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hM₁
      exact mul_le_mul (hUbound p) hBath
        (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) hM₀)
  have hCoord (p : LabelledEndpoints B) : (E p).2.1 0 = p.1 j ∧ (E p).2.2 0 = p.2 j := by
    change (splitCycleConfiguration B split p.1).2 0 = p.1 j ∧
      (splitCycleConfiguration B split p.2).2 0 = p.2 j
    simp only [splitCycleConfiguration_snd, restrictConfiguration, j, Function.comp_apply, and_self]
  have hComplex (p : LabelledEndpoints B) :
      (U p : ℂ) * coldAttractiveSingletonKernelTest b m v s f g p = (R p : ℂ) := by
    change (U p : ℂ) * (((K (E p).1).toReal : ℂ) * (g ((E p).2.1 0) * conj (g ((E p).2.2 0)))) = _
    rw [(hCoord p).1, (hCoord p).2]
    simp only [g, Complex.conj_ofReal, R, Q, Complex.ofReal_mul, G]
  have hUENN (p : LabelledEndpoints B) :
      ENNReal.ofReal (U p) = d * ∑ σ : P, L (p.1, relabelConfiguration B σ p.2) := by
    unfold U symmetrizedAttractiveKernel
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    apply congrArg (d * ·)
    exact Finset.sum_congr rfl fun σ _ ↦ ENNReal.ofReal_toReal
      (staticFieldEndpointKernel_attractive_ne_top B v ht hf hf₀ hfC _)
  have hPoint (p : LabelledEndpoints B) : ENNReal.ofReal (R p) = d * ∑ σ : P, J σ p := by
    unfold R Q
    rw [ENNReal.ofReal_mul (hU₀ p), hUENN, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (staticFieldEndpointKernel_attractive_ne_top A v hs hf hf₀ hfC _),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (freeTorusHeatKernel_ne_top b.side hl _ _),
      ENNReal.ofReal_toReal (freeTorusHeatKernel_ne_top b.side hl _ _), mul_assoc,
      Finset.sum_mul]
    apply congrArg (d * ·)
    apply Finset.sum_congr rfl
    intro σ _
    dsimp only [J, K, G]
    ac_rfl
  change ENNReal.ofReal ((∫ p : LabelledEndpoints B,
      (U p : ℂ) * coldAttractiveSingletonKernelTest b m v s f g p ∂M).re) = _
  simp_rw [hComplex]
  rw [integral_complex_ofReal, Complex.ofReal_re,
    ofReal_integral_eq_lintegral_ofReal hRInt (Eventually.of_forall hR₀)]
  simp_rw [hPoint]
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun σ _ ↦ hJ σ),
    lintegral_finsetSum _ (fun σ _ ↦ hJ σ)]
  simp_rw [wholePeriodInteractingFieldKernel_neg_eq_attractive]
  apply congrArg (d * ·)
  apply Finset.sum_congr rfl
  intro σ _
  apply lintegral_congr
  intro p
  have hTime : T.val⁻¹ - 2 * l = t := by dsimp only [t, s]; ring
  rw [hTime, freeTorusHeatKernel_symm b.side l (p.1 j) x]

/-- The centered physical pairing at the negated field is the raw
singleton product tested by the free heat packet. -/
theorem staticFieldColdOneBodyPairing_neg_eq_rawSingletonProduct
    (b : Box) (m : ℕ) (v : Interaction) (T : Temperature)
    {l : ℝ} (hl : 0 < l) (hShort : l < T.val⁻¹ / 2)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (x : Torus b.side) :
    let B := b.withParticles (m + 1)
    let split : Fin m ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
    let g (y : Torus b.side) := ((freeTorusHeatKernel b.side l x y).toReal : ℂ)
    staticFieldColdOneBodyPairing B v T split l (fun y ↦ -f y) x =
      ENNReal.ofReal ((∫ p : LabelledEndpoints B,
        (symmetrizedAttractiveKernel B v (T.val⁻¹ - (l + l)) f p : ℂ) *
          coldAttractiveSingletonKernelTest b m v (l + l) f g p ∂EndpointVolume B).re) :=
  (ofReal_integral_coldAttractiveSingletonKernelTest_eq b m v T hl hShort hf hf₀ hfC x).symm

end
end BoseEinstein
