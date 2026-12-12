import BoseEinstein.MarkedSegmentCanonicalDominationCombinatorics
import BoseEinstein.MarkedSegmentKernel
import BoseEinstein.ProductDensities
import BoseEinstein.SparseFieldTimeCut

/-!
# Canonical integration of the marked strings at a time cut

The positive-semidefinite comparison for the bath kernel replaces an
off-diagonal entry by the arithmetic mean of its two diagonal entries.
The row and column bounds then integrate the opposite endpoints. Summing
the resulting cut factorial coefficients gives the canonical exponential
moment of a one-body field.
-/

namespace BoseEinstein.MarkedSegment

open MeasureTheory
open OAI.HardSphere
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

private abbrev endpointLaw (μ : Measure X) (k : ℕ) : Measure (Fin k → X) :=
  Measure.pi fun _ ↦ μ

private theorem lintegral_cutRow_le (μ : Measure X) [SigmaFinite μ] (k : ℕ)
    {K : X × X → ℝ≥0∞} {g : (Fin k → X) → ℝ≥0∞} {f : X → ℝ≥0∞}
    (hK : Measurable K) (hg : Measurable g)
    (hrow : ∀ x, (∫⁻ y, K (x, y) ∂μ) ≤ f x) :
    (∫⁻ p, g p.1 * (∏ i, K (p.1 i, p.2 i)) ∂(endpointLaw μ k).prod (endpointLaw μ k)) ≤
      ∫⁻ x, g x * (∏ i, f (x i)) ∂endpointLaw μ k := by
  have hM : Measurable (fun p : (Fin k → X) × (Fin k → X) ↦ ∏ i, K (p.1 i, p.2 i)) :=
    Finset.measurable_fun_prod _ fun i _ ↦
      hK.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hInt : Measurable (fun p : (Fin k → X) × (Fin k → X) ↦
      g p.1 * ∏ i, K (p.1 i, p.2 i)) := (hg.comp measurable_fst).mul hM
  rw [lintegral_prod _ hInt.aemeasurable]
  apply lintegral_mono
  intro x
  have hm (i : Fin k) : Measurable (fun y ↦ K (x i, y)) :=
    hK.comp (measurable_const.prodMk measurable_id)
  have hProd : Measurable (fun y : Fin k → X ↦ ∏ i, K (x i, y i)) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (hm i).comp (measurable_pi_apply i)
  change (∫⁻ y : Fin k → X, g x * (∏ i, K (x i, y i)) ∂endpointLaw μ k) ≤ _
  rw [lintegral_const_mul _ hProd]
  change g x * (∫⁻ y : Fin k → X, ∏ i, K (x i, y i) ∂Measure.pi (fun _ : Fin k ↦ μ)) ≤ _
  rw [BoseEinstein.lintegral_fintype_prod_ennreal (fun _ : Fin k ↦ μ)
      (fun i y ↦ K (x i, y)) hm]
  exact mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ ↦ hrow (x i))

/-- The row and column bounds on a nonnegative string kernel reduce its
pairing with a bath density kernel to an integral against the diagonal.
The hypothesis `hdiag` is the arithmetic-mean consequence of positivity. -/
theorem lintegral_stringCut_le (μ : Measure X) [SigmaFinite μ] (k : ℕ)
    {K : X × X → ℝ≥0∞} {γ : (Fin k → X) × (Fin k → X) → ℝ≥0∞}
    {g : (Fin k → X) → ℝ≥0∞} {f : X → ℝ≥0∞}
    (hK : Measurable K) (hg : Measurable g)
    (hdiag : ∀ x y, γ (x, y) ≤ (2 : ℝ≥0∞)⁻¹ * g x + (2 : ℝ≥0∞)⁻¹ * g y)
    (hrow : ∀ x, (∫⁻ y, K (x, y) ∂μ) ≤ f x)
    (hcol : ∀ y, (∫⁻ x, K (x, y) ∂μ) ≤ f y) :
    (∫⁻ p, γ p * (∏ i, K (p.1 i, p.2 i)) ∂(endpointLaw μ k).prod (endpointLaw μ k)) ≤
      ∫⁻ x, g x * (∏ i, f (x i)) ∂endpointLaw μ k := by
  let ν := endpointLaw μ k
  let A (p : (Fin k → X) × (Fin k → X)) := ∏ i, K (p.1 i, p.2 i)
  let L (p : (Fin k → X) × (Fin k → X)) := g p.1 * A p
  let R (p : (Fin k → X) × (Fin k → X)) := g p.2 * A p
  have hA : Measurable A := Finset.measurable_fun_prod _ fun i _ ↦
    hK.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hL : Measurable L := (hg.comp measurable_fst).mul hA
  have hR : Measurable R := (hg.comp measurable_snd).mul hA
  let B := ∫⁻ x, g x * (∏ i, f (x i)) ∂ν
  have hLeft : (∫⁻ p, L p ∂ν.prod ν) ≤ B := lintegral_cutRow_le μ k hK hg hrow
  have hRight : (∫⁻ p, R p ∂ν.prod ν) ≤ B := by
    rw [← (Measure.measurePreserving_swap (μ := ν) (ν := ν)).map_eq,
      lintegral_map hR measurable_swap]
    exact lintegral_cutRow_le μ k (hK.comp measurable_swap) hg hcol
  change (∫⁻ p, γ p * A p ∂ν.prod ν) ≤ B
  calc
    _ ≤ ∫⁻ p, (2 : ℝ≥0∞)⁻¹ * L p + (2 : ℝ≥0∞)⁻¹ * R p ∂ν.prod ν :=
      lintegral_mono fun p ↦ by
        simpa only [L, R, add_mul, mul_assoc] using mul_le_mul' (hdiag p.1 p.2) (le_refl (A p))
    _ = (2 : ℝ≥0∞)⁻¹ * (∫⁻ p, L p ∂ν.prod ν) +
        (2 : ℝ≥0∞)⁻¹ * (∫⁻ p, R p ∂ν.prod ν) := by
      rw [lintegral_add_left (hL.const_mul _), lintegral_const_mul _ hL, lintegral_const_mul _ hR]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * B + (2 : ℝ≥0∞)⁻¹ * B :=
      add_le_add (mul_le_mul' le_rfl hLeft) (mul_le_mul' le_rfl hRight)
    _ = B := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- The actual canonical time-cut law bounds the sum over unordered
strings once the reduced diagonal kernels are normalized as ordered
position factorial densities. The prefactor is the tilted canonical
partition-function ratio, which can be supplied together with a cut
exponential moment bound. -/
theorem canonicalCut_stringWeight_le (b : Box) (v : Interaction) (T : Temperature)
    {K : Torus b.side × Torus b.side → ℝ≥0∞} (hK : Measurable K)
    (γ : (k : ℕ) → ((Fin k → Torus b.side) × (Fin k → Torus b.side)) → ℝ≥0∞)
    (g : (k : ℕ) → (Fin k → Torus b.side) → ℝ≥0∞) (hg : ∀ k, Measurable (g k))
    (hdiag : ∀ k x y, γ k (x, y) ≤ (2 : ℝ≥0∞)⁻¹ * g k x + (2 : ℝ≥0∞)⁻¹ * g k y)
    (hfactorial : ∀ (k : ℕ) (F : (Fin k → Torus b.side) → ℝ≥0∞), Measurable F →
      (∫⁻ x, g k x * F x ∂endpointLaw (volume : Measure (Torus b.side)) k) =
        ∫⁻ x, (∑ e : Fin k ↪ Fin b.particles, F (x ∘ e)) ∂canonicalCutLaw b v T)
    (ψ : Torus b.side → ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x)
    {s : ℝ} (hs : 0 ≤ s)
    (hrow : ∀ x, (∫⁻ y, K (x, y)) ≤ ENNReal.ofReal (s * ψ x))
    (hcol : ∀ y, (∫⁻ x, K (x, y)) ≤ ENNReal.ofReal (s * ψ y))
    {q B : ℝ≥0∞}
    (hcut : q * (∫⁻ x, ENNReal.ofReal (Real.exp (s * cutFieldSum b ψ x)) ∂canonicalCutLaw b v T) ≤ B) :
    q * (∑ k ∈ Finset.range (b.particles + 1), (k.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ p, γ k p * (∏ i, K (p.1 i, p.2 i))
        ∂(endpointLaw (volume : Measure (Torus b.side)) k).prod
          (endpointLaw (volume : Measure (Torus b.side)) k)) ≤ B := by
  let f (x : Torus b.side) := ENNReal.ofReal (s * ψ x)
  have hf : Measurable f := (hψ.const_mul s).ennreal_ofReal
  have hM (k : ℕ) : Measurable (fun x : Fin k → Torus b.side ↦ ∏ i, f (x i)) :=
    Finset.measurable_fun_prod _ fun i _ ↦ hf.comp (measurable_pi_apply i)
  have hWt (S : Finset (Fin b.particles)) :
      Measurable (fun x : Configuration b ↦ ∏ i ∈ S, f (x i)) :=
    Finset.measurable_fun_prod _ fun i _ ↦ hf.comp (measurable_pi_apply i)
  let U (k : ℕ) (x : Configuration b) :=
    ∑ S ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k, ∏ i ∈ S, f (x i)
  have hU (k : ℕ) : Measurable (U k) := Finset.measurable_fun_sum _ fun S _ ↦ hWt S
  have hCoeff (k : ℕ) : (k.factorial : ℝ≥0∞)⁻¹ *
      (∫⁻ p, γ k p * (∏ i, K (p.1 i, p.2 i))
        ∂(endpointLaw (volume : Measure (Torus b.side)) k).prod
          (endpointLaw (volume : Measure (Torus b.side)) k)) ≤
      ∫⁻ x, U k x ∂canonicalCutLaw b v T := by
    refine (mul_le_mul' le_rfl (lintegral_stringCut_le volume k hK (hg k)
      (hdiag k) hrow hcol)).trans_eq ?_
    rw [hfactorial k _ (hM k)]
    have hE : Measurable (fun x : Configuration b ↦ ∑ e : Fin k ↪ Fin b.particles,
        ∏ i, f ((x ∘ e) i)) := Finset.measurable_fun_sum _ fun e _ ↦
      Finset.measurable_fun_prod _ fun i _ ↦ hf.comp (measurable_pi_apply (e i))
    rw [← lintegral_const_mul _ hE]
    apply lintegral_congr
    intro x
    exact (sum_unorderedWeight_eq_factorial (f ∘ x) k).symm
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ ↦ hCoeff k)).trans ?_
  rw [← lintegral_finsetSum _ (fun k _ ↦ hU k)]
  refine (mul_le_mul' le_rfl (lintegral_mono fun x ↦ ?_)).trans hcut
  simp_rw [U]
  rw [show (∑ k ∈ Finset.range (b.particles + 1), ∑ S ∈
      (Finset.univ : Finset (Fin b.particles)).powersetCard k, ∏ i ∈ S, f (x i)) = _ by
    simpa only [Fintype.card_fin, Function.comp_apply] using sum_unorderedWeight_eq_prod (f ∘ x)]
  simpa only [cutFieldSum, Finset.mul_sum, Function.comp_apply, f] using
    prod_one_add_ofReal_le_exp_sum (fun i ↦ s * ψ (x i)) (fun i ↦ mul_nonneg hs (hψ₀ (x i)))

end
end BoseEinstein.MarkedSegment
