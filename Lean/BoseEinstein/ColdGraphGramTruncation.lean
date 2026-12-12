import BoseEinstein.CanonicalMarkedColdHeatTraceClass
import BoseEinstein.CanonicalMarkedColdSmearedArcBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Finite Gram cutoffs in the physical short-arc trace -/

namespace BoseEinstein

open MeasureTheory Filter
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

open private basis_hasSum_norm_sq from BoseEinstein.LocalExchangeOutputMarginal
open private coldHeatFeatureRow inner_coldHeatFeatureRow memLp_coldHeatFeature
  memLp_coldHeatFeature_row from BoseEinstein.CanonicalMarkedColdHeatTraceClass
open private smearedArcWave from BoseEinstein.CanonicalMarkedColdSmearedTrace

noncomputable section

/-- Finite section of the physical localized heat kernel's Gram expansion. -/
def coldHeatGramSection (L : SideLength) {J : Type*}
    (B : HilbertBasis J ℂ (ColdTorusL2 L)) (F : ColdTorusPairL2 L)
    (S : Finset J) (p : Torus L × Torus L) : ℂ :=
  ∑ j ∈ S, localExchangeOutputColumn F (B j) p.1 * conj (localExchangeOutputColumn F (B j) p.2)

theorem measurable_coldHeatGramSection (L : SideLength) {J : Type*}
    (B : HilbertBasis J ℂ (ColdTorusL2 L)) (F : ColdTorusPairL2 L) (S : Finset J) :
    Measurable (coldHeatGramSection L B F S) := by
  apply Finset.measurable_fun_sum S
  intro j _
  have h := (Lp.stronglyMeasurable (localExchangeOutputColumn F (B j))).measurable
  exact (h.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (h.comp measurable_snd))

private theorem finite_gramSection_norm_le {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis J ℂ H) (u v : H) (S : Finset J) :
    ‖∑ j ∈ S, ⟪B j, u⟫_ℂ * conj ⟪B j, v⟫_ℂ‖ ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  have hsum (z : H) : (∑ j ∈ S, ‖⟪B j, z⟫_ℂ‖ ^ 2) ≤ ‖z‖ ^ 2 := by
    rw [← (basis_hasSum_norm_sq B z).tsum_eq]
    exact (basis_hasSum_norm_sq B z).summable.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
  calc
    _ ≤ ∑ j ∈ S, ‖⟪B j, u⟫_ℂ * conj ⟪B j, v⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ S, (‖⟪B j, u⟫_ℂ‖ ^ 2 + ‖⟪B j, v⟫_ℂ‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_conj]
      nlinarith only [sq_nonneg (‖⟪B j, u⟫_ℂ‖ - ‖⟪B j, v⟫_ℂ‖)]
    _ = ((∑ j ∈ S, ‖⟪B j, u⟫_ℂ‖ ^ 2) + ∑ j ∈ S, ‖⟪B j, v⟫_ℂ‖ ^ 2) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ _ := by linarith only [hsum u, hsum v]

/-- Every finite cutoff is controlled by the same localized return density, even though its
off-diagonal entries may be complex. The bound holds on one full-measure set for all cutoffs. -/
theorem ae_norm_coldHeatGramSection_le (L : SideLength) {h : ℝ} (hh : 0 < h)
    {ψ : Torus L → ℝ} (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hInt : Integrable ψ)
    {M : ℝ} (hM : ∀ x, ψ x ≤ M) {J : Type*} [Countable J]
    (B : HilbertBasis J ℂ (ColdTorusL2 L)) :
    let F := coldHeatFeatureWave L hh hψ hψ₀ hInt
    let D := (freeTorusHeatKernel L (h + h) 0 0).toReal * M
    ∀ᵐ p : Torus L × Torus L ∂((volume : Measure (Torus L)).prod volume),
      ∀ S, ‖coldHeatGramSection L B F S p‖ ≤ D := by
  intro F D
  let μ := (volume : Measure (Torus L))
  let Row := coldHeatFeatureRow L hh hψ
  have hF : F =ᵐ[μ.prod μ] fun p ↦ (coldLocalizedHeatFeature L h ψ p.1 p.2 : ℂ) :=
    (memLp_coldHeatFeature L hh hψ hψ₀ hInt).coeFn_toLp
  have hRow (j : J) : localExchangeOutputColumn F (B j) =ᵐ[μ] fun x ↦ ⟪B j, Row x⟫_ℂ := by
    filter_upwards [localExchangeOutputColumn_ae F (B j), Measure.ae_ae_of_ae_prod hF] with x hCol hFx
    rw [hCol, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hFx, (memLp_coldHeatFeature_row L hh hψ x).coeFn_toLp] with y hFy hRy
    rw [RCLike.inner_apply, hFy, show Row x y = _ from hRy]
    ring
  have hDiag (x : Torus L) : freeTorusHeatKernel L (h + h) x x = freeTorusHeatKernel L (h + h) 0 0 := by
    simp only [freeTorusHeatKernel, sub_self, Pi.zero_apply]
  have hNorm (x : Torus L) : ‖Row x‖ ^ 2 ≤ D := by
    have hEq := inner_coldHeatFeatureRow L hh hψ x x
    rw [inner_self_eq_norm_sq_to_K] at hEq
    have hReal : ‖Row x‖ ^ 2 = coldLocalizedHeatKernel L h ψ x x := by
      have hCast : ((‖Row x‖ ^ 2 : ℝ) : ℂ) = (‖Row x‖ : ℂ) ^ 2 := map_pow Complex.ofRealHom _ _
      exact Complex.ofReal_injective (hCast.trans hEq)
    rw [hReal, coldLocalizedHeatKernel, hDiag, mul_comm (Real.sqrt (ψ x)), mul_assoc,
      ← pow_two, Real.sq_sqrt (hψ₀ x)]
    exact mul_le_mul_of_nonneg_left (hM x) ENNReal.toReal_nonneg
  have hAll := ae_all_iff.mpr hRow
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hAll,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hAll] with p hp₁ hp₂
  intro S
  unfold coldHeatGramSection
  simp only [hp₁, hp₂]
  exact (finite_gramSection_norm_le B (Row p.1) (Row p.2) S).trans (by linarith only [hNorm p.1, hNorm p.2])

private theorem quasiMeasurePreserving_coldHeatArcEnd (b : Box) (i : Fin b.particles) :
    Measure.QuasiMeasurePreserving (fun p : LabelledEndpoints b ↦ (p.2 i, p.1 i)) (EndpointVolume b)
      ((volume : Measure (Torus b.side)).prod volume) := by
  have hEval := Measure.quasiMeasurePreserving_eval (fun _ : Fin b.particles ↦ (volume : Measure (Torus b.side))) i
  exact (QuasiMeasurePreserving.prodMap hEval hEval).comp
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).quasiMeasurePreserving

set_option maxHeartbeats 1250000 in
/-- Removing the Gram cutoff commutes with the integral of an arbitrary integrable endpoint test
at every fixed number of labelled arcs. The estimate uses the same bound for all finite subsets
of columns and therefore does not require an ordering of the basis. -/
theorem tendsto_integral_coldHeatGramSection_prod (b : Box) {h : ℝ} (hh : 0 < h)
    {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hInt : Integrable ψ)
    {M : ℝ} (hM : ∀ x, ψ x ≤ M) {J : Type*} [Countable J]
    (B : HilbertBasis J ℂ (ColdTorusL2 b.side))
    {test : LabelledEndpoints b → ℂ} (htest : Integrable test (EndpointVolume b)) :
    let F := coldHeatFeatureWave b.side hh hψ hψ₀ hInt
    Tendsto (fun S : Finset J ↦ ∫ p, test p *
      (∏ i : Fin b.particles, coldHeatGramSection b.side B F S (p.2 i, p.1 i)) ∂EndpointVolume b)
      atTop (𝓝 (∫ p, test p *
        (∏ i : Fin b.particles, (coldLocalizedHeatKernel b.side h ψ (p.2 i) (p.1 i) : ℂ)) ∂EndpointVolume b)) := by
  intro F
  let μ := (volume : Measure (Torus b.side))
  let ν := EndpointVolume b
  let D := (freeTorusHeatKernel b.side (h + h) 0 0).toReal * M
  let coord (i : Fin b.particles) (p : LabelledEndpoints b) := (p.2 i, p.1 i)
  have hCoord (i : Fin b.particles) : Measure.QuasiMeasurePreserving (coord i) ν (μ.prod μ) := by
    exact quasiMeasurePreserving_coldHeatArcEnd b i
  have hBound := ae_norm_coldHeatGramSection_le b.side hh hψ hψ₀ hInt hM B
  have hSeries := ae_hasSum_coldLocalizedHeatKernel_columns b.side hh hψ hψ₀ hInt B
  let f (S : Finset J) (p : LabelledEndpoints b) := test p *
    (∏ i : Fin b.particles, coldHeatGramSection b.side B F S (coord i p))
  apply tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖test p‖ * D ^ b.particles)
  · apply Eventually.of_forall
    intro S
    change AEStronglyMeasurable (f S) ν
    exact htest.aestronglyMeasurable.mul
      (Finset.measurable_fun_prod _ fun i _ ↦ (measurable_coldHeatGramSection _ B F S).comp
        (hCoord i).measurable).aestronglyMeasurable
  · apply Eventually.of_forall
    intro S
    filter_upwards [ae_all_iff.mpr (fun i ↦ (hCoord i).ae hBound)] with p hp
    change ‖f S p‖ ≤ _
    rw [show ‖f S p‖ = ‖test p‖ * ∏ i : Fin b.particles, ‖coldHeatGramSection b.side B F S (coord i p)‖ by
      simp only [f, norm_mul, norm_prod]]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← show (∏ _ : Fin b.particles, D) = D ^ b.particles from by simp]
    exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (coldHeatGramSection b.side B F S (coord i p)))
      (fun i _ ↦ hp i S)
  · exact htest.norm.mul_const _
  · filter_upwards [ae_all_iff.mpr (fun i ↦ (hCoord i).ae hSeries)] with p hp
    apply tendsto_const_nhds.mul
    exact tendsto_finsetProd _ (fun i _ ↦ hp i)

private theorem integrable_coldRemovedArcKernel_toComplex (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) {s rest : ℝ} (hs : 0 < s) (hRest : 0 < rest) :
    Integrable (fun p ↦ ((canonicalColdRemovedArcKernel b m k a s rest p).toReal : ℂ))
      (EndpointVolume (b.withParticles k)) := by
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let C := b.withParticles k
  let K := hardSphereBridgeKernel A a s
  let H := symmetrizedHeatKernel B (.hardSphere a) rest
  let μ := EndpointVolume A
  obtain ⟨C₁, hC₁, hK⟩ := bridgeEndpointKernel_bounded A hs
    (interactionPathWeight_le_one A (.hardSphere a) hs.le)
  obtain ⟨C₂, hC₂, hH⟩ := symmetrizedHeatKernel_bounded B (.hardSphere a) hRest
  let D := (C₁ * ENNReal.ofReal C₂) * μ Set.univ
  have hFinite : D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC₁ ENNReal.ofReal_ne_top) (measure_ne_top _ _)
  apply (integrable_const D.toReal).mono'
    (Complex.continuous_ofReal.measurable.comp
      (measurable_canonicalColdRemovedArcKernel b m k a s rest).ennreal_toReal).aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  change ‖((canonicalColdRemovedArcKernel b m k a s rest p).toReal : ℂ)‖ ≤ D.toReal
  rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_mono hFinite
  unfold canonicalColdRemovedArcKernel
  exact (lintegral_mono fun q ↦ mul_le_mul' (hK q) (ENNReal.ofReal_le_ofReal (hH _))).trans_eq
    (lintegral_const _)

set_option maxHeartbeats 1250000 in
/-- The physical removal trace is the limit of the smeared rank-one tensor traces over all
ordered tuples of retained columns. In particular tuples with repeated columns are retained. -/
theorem tendsto_sum_coldRemovedArcSmearedProductIntegral (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) {s rest h : ℝ} (hs : 0 < s) (hRest : 0 < rest) (hh : 0 < h)
    {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hInt : Integrable ψ)
    {M : ℝ} (hM : ∀ x, ψ x ≤ M) {J : Type*} [Countable J]
    (B : HilbertBasis J ℂ (ColdTorusL2 b.side)) :
    let F := coldHeatFeatureWave b.side hh hψ hψ₀ hInt
    Tendsto (fun S : Finset J ↦ ∑ g : Fin k → S,
      coldRemovedArcSmearedProductIntegral b m k a s rest
        (fun i ↦ localExchangeOutputColumn F (B (g i)))) atTop
      (𝓝 (∫ p : LabelledEndpoints (b.withParticles k),
        ((canonicalColdRemovedArcKernel b m k a s rest p).toReal : ℂ) *
          (∏ i : Fin k, (coldLocalizedHeatKernel b.side h ψ (p.2 i) (p.1 i) : ℂ))
        ∂EndpointVolume (b.withParticles k))) := by
  classical
  intro F
  let C := b.withParticles k
  let ν := EndpointVolume C
  let test (p : LabelledEndpoints C) := ((canonicalColdRemovedArcKernel b m k a s rest p).toReal : ℂ)
  let D := (freeTorusHeatKernel b.side (h + h) 0 0).toReal * M
  let col (j : J) := localExchangeOutputColumn F (B j)
  have hTest : Integrable test ν := integrable_coldRemovedArcKernel_toComplex b m k a hs hRest
  have hSection := ae_norm_coldHeatGramSection_le b.side hh hψ hψ₀ hInt hM B
  have hEq (S : Finset J) : (∑ g : Fin k → S, coldRemovedArcSmearedProductIntegral b m k a s rest
      (fun i ↦ col (g i))) = ∫ p, test p *
        (∏ i : Fin k, coldHeatGramSection b.side B F S (p.2 i, p.1 i)) ∂ν := by
    let G (g : Fin k → S) (p : LabelledEndpoints C) := test p *
      ∏ i : Fin k, coldHeatGramSection b.side B F {(g i : J)} (p.2 i, p.1 i)
    have hG : ∀ g, Integrable (G g) ν := by
      intro g
      apply (hTest.norm.mul_const (D ^ k)).mono'
      · exact hTest.aestronglyMeasurable.mul
          (Finset.measurable_fun_prod _ fun i _ ↦ (measurable_coldHeatGramSection _ B F {(g i : J)}).comp
            (quasiMeasurePreserving_coldHeatArcEnd C i).measurable).aestronglyMeasurable
      · filter_upwards [ae_all_iff.mpr (fun i ↦ (quasiMeasurePreserving_coldHeatArcEnd C i).ae hSection)] with p hp
        simp only [G, norm_mul, norm_prod]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [← show (∏ _ : Fin k, D) = D ^ k from by simp]
        exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (coldHeatGramSection b.side B F {(g i : J)} (p.2 i, p.1 i)))
          (fun i _ ↦ hp i {(g i : J)})
    have hSmeared (g : Fin k → S) : coldRemovedArcSmearedProductIntegral b m k a s rest
        (fun i ↦ col (g i)) = ∫ p, G g p ∂ν := by
      unfold coldRemovedArcSmearedProductIntegral
      apply integral_congr_ae
      apply Eventually.of_forall
      intro p
      simp only [smearedArcWave, G, coldHeatGramSection, Finset.sum_singleton, map_prod, Finset.prod_mul_distrib, col, test]
    simp_rw [hSmeared]
    rw [← integral_finsetSum _ (fun g _ ↦ hG g)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    simp only [G, coldHeatGramSection, Finset.sum_singleton, ← Finset.mul_sum]
    congr 1
    simp_rw [← Finset.sum_coe_sort S]
    exact (Fintype.prod_sum (fun (i : Fin k) (j : S) ↦ col j (p.2 i) * conj (col j (p.1 i)))).symm
  change Tendsto (fun S : Finset J ↦ ∑ g : Fin k → S,
    coldRemovedArcSmearedProductIntegral b m k a s rest (fun i ↦ col (g i))) atTop _
  simp_rw [hEq]
  exact tendsto_integral_coldHeatGramSection_prod C hh hψ hψ₀ hInt hM B hTest

end
end BoseEinstein
