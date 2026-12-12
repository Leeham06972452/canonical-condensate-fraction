import BoseEinstein.MarkedSegmentCanonicalDominationCut
import BoseEinstein.TerminalShortCycleMassFactorial

/-!
# The whole-period ring and string coefficient

The segment degree is counted before any upper bound is applied. Positivity
then allows that constraint to be dropped in the fixed bath sector. The
ring multiplicities give exponential series, and the ordered string lengths
give a product of summed kernels before the time-cut bound is applied.
-/

namespace BoseEinstein.MarkedSegment

open MeasureTheory
open OAI.HardSphere
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- The activity of a ring of `j + 1` segments, with its root forgotten. -/
def segmentRingActivity (μ : Measure X) (U : X × X → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  (∫⁻ x, kernelPower μ U j (x, x) ∂μ) / ((j + 1 : ℕ) : ℝ≥0∞)

/-- The contribution of an unordered collection with multiplicities `r`. -/
def segmentRingProfileWeight (μ : Measure X) (U : X × X → ℝ≥0∞) {k : ℕ}
    (r : Fin k → Fin (k + 1)) : ℝ≥0∞ :=
  ∏ j, segmentRingActivity μ U j.val ^ (r j).val / ((r j).val.factorial : ℝ≥0∞)

/-- The unrestricted finite sum factors into one factorial series for
each allowed ring length. -/
theorem sum_segmentRingProfileWeight_eq_prod (μ : Measure X) (U : X × X → ℝ≥0∞) (k : ℕ) :
    (∑ r : Fin k → Fin (k + 1), segmentRingProfileWeight μ U r) =
      ∏ j : Fin k, ∑ m : Fin (k + 1),
        segmentRingActivity μ U j.val ^ m.val / (m.val.factorial : ℝ≥0∞) :=
  (Fintype.prod_sum (fun (j : Fin k) (m : Fin (k + 1)) ↦
    segmentRingActivity μ U j.val ^ m.val / (m.val.factorial : ℝ≥0∞))).symm

private abbrev cutMeasure (μ : Measure X) (s : ℕ) : Measure (Fin s → X) :=
  Measure.pi fun _ ↦ μ

/-- Pair the ordered strings of lengths `(l i).val + 1` with the ordered
bath density kernel. The factor for forgetting the order is applied to the
coefficient as a whole. -/
def segmentStringProfileWeight (μ : Measure X) (U : X × X → ℝ≥0∞) {k s : ℕ}
    (γ : (Fin s → X) × (Fin s → X) → ℝ≥0∞) (l : Fin s → Fin k) : ℝ≥0∞ :=
  ∫⁻ p, γ p * (∏ i, kernelPower μ U (l i).val (p.1 i, p.2 i))
    ∂(cutMeasure μ s).prod (cutMeasure μ s)

/-- The degree-`k` coefficient in a fixed sector with `a` available cuts.
The ordered strings can occupy at most `a` distinct cuts. Every length and
each ring multiplicity are at most `k` on the degree constraint. -/
def segmentRingStringCoefficient (μ : Measure X) (U : X × X → ℝ≥0∞) (a k : ℕ)
    (γ : (s : ℕ) → (Fin s → X) × (Fin s → X) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ s ∈ Finset.range (a + 1), ∑ r : Fin k → Fin (k + 1), ∑ l : Fin s → Fin k,
    if (∑ j, (j.val + 1) * (r j).val) + (∑ i, ((l i).val + 1)) = k then
      segmentRingProfileWeight μ U r *
        ((s.factorial : ℝ≥0∞)⁻¹ * segmentStringProfileWeight μ U (γ s) l)
    else 0

/-- Dropping the degree constraint leaves independent ring and string sums
in the same bath sector. -/
theorem segmentRingStringCoefficient_le_ringSum_mul_stringSum
    (μ : Measure X) (U : X × X → ℝ≥0∞) (a k : ℕ)
    (γ : (s : ℕ) → (Fin s → X) × (Fin s → X) → ℝ≥0∞) :
    segmentRingStringCoefficient μ U a k γ ≤
      (∑ r : Fin k → Fin (k + 1), segmentRingProfileWeight μ U r) *
        ∑ s ∈ Finset.range (a + 1), (s.factorial : ℝ≥0∞)⁻¹ *
          ∑ l : Fin s → Fin k, segmentStringProfileWeight μ U (γ s) l := by
  unfold segmentRingStringCoefficient
  calc
    _ ≤ ∑ s ∈ Finset.range (a + 1), ∑ r : Fin k → Fin (k + 1), ∑ l : Fin s → Fin k,
        segmentRingProfileWeight μ U r *
          ((s.factorial : ℝ≥0∞)⁻¹ * segmentStringProfileWeight μ U (γ s) l) := by
      refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun r _ ↦
        Finset.sum_le_sum fun l _ ↦ ?_
      split_ifs <;> simp
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Finset.mul_sum]

private def truncatedStringKernel (μ : Measure X) (U : X × X → ℝ≥0∞) (k : ℕ)
    (p : X × X) : ℝ≥0∞ :=
  ∑ j : Fin k, kernelPower μ U j.val p

private theorem measurable_truncatedStringKernel (μ : Measure X) [SFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) (k : ℕ) :
    Measurable (truncatedStringKernel μ U k) :=
  Finset.measurable_fun_sum _ fun j _ ↦ measurable_kernelPower μ hU j.val

private theorem truncatedStringKernel_le (μ : Measure X) (U : X × X → ℝ≥0∞)
    (k : ℕ) (p : X × X) :
    truncatedStringKernel μ U k p ≤ stringKernel μ U p := by
  unfold truncatedStringKernel stringKernel
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ kernelPower μ U j p)]
  exact ENNReal.sum_le_tsum _

private theorem sum_segmentStringProfileWeight_eq (μ : Measure X) [SigmaFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) (k s : ℕ)
    {γ : (Fin s → X) × (Fin s → X) → ℝ≥0∞} (hγ : Measurable γ) :
    (∑ l : Fin s → Fin k, segmentStringProfileWeight μ U γ l) =
      ∫⁻ p, γ p * (∏ i, truncatedStringKernel μ U k (p.1 i, p.2 i))
        ∂(cutMeasure μ s).prod (cutMeasure μ s) := by
  unfold segmentStringProfileWeight
  rw [← lintegral_finsetSum _ (fun l _ ↦ ?_)]
  · apply lintegral_congr
    intro p
    rw [← Finset.mul_sum]
    congr 1
    exact (Fintype.prod_sum (fun i (j : Fin k) ↦ kernelPower μ U j.val (p.1 i, p.2 i))).symm
  · exact hγ.mul (Finset.measurable_fun_prod _ fun i _ ↦
      (measurable_kernelPower μ hU (l i).val).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)))

private theorem sum_segmentRingProfileWeight_le (μ : Measure X) (U : X × X → ℝ≥0∞)
    (k : ℕ) {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : (∑' j : ℕ, segmentRingActivity μ U j) ≤ ENNReal.ofReal R) :
    (∑ r : Fin k → Fin (k + 1), segmentRingProfileWeight μ U r) ≤
      ENNReal.ofReal (Real.exp R) := by
  have hsum : (∑ j : Fin k, segmentRingActivity μ U j.val) ≤ ENNReal.ofReal R := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (ENNReal.sum_le_tsum _).trans hR
  have hfinite (j : Fin k) : segmentRingActivity μ U j.val ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum j.val).trans hR)
  refine (shortCycleFactorialProfileSum_le_exp_ennreal Finset.univ
    (fun j : Fin k ↦ segmentRingActivity μ U j.val) hfinite).trans ?_
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
  rw [← ENNReal.toReal_sum (fun j _ ↦ hfinite j)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans_eq (ENNReal.toReal_ofReal hR₀)

/-- Combine the ring exponential and the canonical time-cut moment for the
exact degree-`k` ring/string coefficient. The arbitrary nonnegative `ρ`
can include the tilted partition-function ratio of the fixed bath sector. -/
theorem canonicalSegmentRingStringCoefficient_le_exp
    (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    (γ : (s : ℕ) → ((Fin s → Torus b.side) × (Fin s → Torus b.side)) → ℝ≥0∞)
    (hγ : ∀ s, Measurable (γ s))
    (g : (s : ℕ) → (Fin s → Torus b.side) → ℝ≥0∞) (hg : ∀ s, Measurable (g s))
    (hdiag : ∀ s x y, γ s (x, y) ≤ (2 : ℝ≥0∞)⁻¹ * g s x + (2 : ℝ≥0∞)⁻¹ * g s y)
    (hfactorial : ∀ (s : ℕ) (F : (Fin s → Torus b.side) → ℝ≥0∞), Measurable F →
      (∫⁻ x, g s x * F x ∂Measure.pi (fun _ : Fin s ↦ volume)) =
        ∫⁻ x, (∑ e : Fin s ↪ Fin b.particles, F (x ∘ e)) ∂canonicalCutLaw b v T)
    (ψ : Torus b.side → ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x)
    {t R E : ℝ} (ht : 0 ≤ t) (hR₀ : 0 ≤ R)
    (hR : (∑' j : ℕ, segmentRingActivity volume U j) ≤ ENNReal.ofReal R)
    (hrow : ∀ x, (∫⁻ y, stringKernel volume U (x, y)) ≤ ENNReal.ofReal (t * ψ x))
    (hcol : ∀ y, (∫⁻ x, stringKernel volume U (x, y)) ≤ ENNReal.ofReal (t * ψ y))
    {ρ : ℝ≥0∞} (hcut : ρ *
      (∫⁻ x, ENNReal.ofReal (Real.exp (t * cutFieldSum b ψ x)) ∂canonicalCutLaw b v T) ≤
        ENNReal.ofReal (Real.exp E)) :
    ρ * segmentRingStringCoefficient volume U b.particles k γ ≤
      ENNReal.ofReal (Real.exp (R + E)) := by
  have hStrings := canonicalCut_stringWeight_le b v T (measurable_truncatedStringKernel volume hU k)
    γ g hg hdiag hfactorial ψ hψ hψ₀ ht
    (fun x ↦ (lintegral_mono fun y ↦ truncatedStringKernel_le volume U k (x, y)).trans (hrow x))
    (fun y ↦ (lintegral_mono fun x ↦ truncatedStringKernel_le volume U k (x, y)).trans (hcol y))
    hcut
  calc
    _ ≤ ρ * ((∑ r : Fin k → Fin (k + 1), segmentRingProfileWeight volume U r) *
        ∑ s ∈ Finset.range (b.particles + 1), (s.factorial : ℝ≥0∞)⁻¹ *
          ∫⁻ p, γ s p * (∏ i, truncatedStringKernel volume U k (p.1 i, p.2 i))
            ∂(cutMeasure volume s).prod (cutMeasure volume s)) := by
      apply mul_le_mul' le_rfl
      simpa only [sum_segmentStringProfileWeight_eq volume hU k _ (hγ _)] using
        segmentRingStringCoefficient_le_ringSum_mul_stringSum volume U b.particles k γ
    _ ≤ ENNReal.ofReal (Real.exp R) * ENNReal.ofReal (Real.exp E) := by
      rw [mul_left_comm]
      exact mul_le_mul' (sum_segmentRingProfileWeight_le volume U k hR₀ hR) hStrings
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]

/-- The whole-period coefficient bound with the geometric majorants
evaluated at one-step cost at most one half. Here `D` bounds the
one-segment diagonal mass, `M` bounds the kernel, and `A` bounds the
field integral. The time-cut input is evaluated at `2 * θ`. The factor
`2⁻ᵏ` is the one extracted by the bridge majorant before removal. -/
theorem weightedCanonicalSegmentRingStringCoefficient_le_exp
    (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    (γ : (s : ℕ) → ((Fin s → Torus b.side) × (Fin s → Torus b.side)) → ℝ≥0∞)
    (hγ : ∀ s, Measurable (γ s))
    (g : (s : ℕ) → (Fin s → Torus b.side) → ℝ≥0∞) (hg : ∀ s, Measurable (g s))
    (hdiag : ∀ s x y, γ s (x, y) ≤ (2 : ℝ≥0∞)⁻¹ * g s x + (2 : ℝ≥0∞)⁻¹ * g s y)
    (hfactorial : ∀ (s : ℕ) (F : (Fin s → Torus b.side) → ℝ≥0∞), Measurable F →
      (∫⁻ x, g s x * F x ∂Measure.pi (fun _ : Fin s ↦ volume)) =
        ∫⁻ x, (∑ e : Fin s ↪ Fin b.particles, F (x ∘ e)) ∂canonicalCutLaw b v T)
    (ψ : Torus b.side → ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x)
    {θ D M A E : ℝ} (hθ : 0 ≤ θ) (hD : 0 ≤ D) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hmax : ∀ p, U p ≤ ENNReal.ofReal M)
    (hTrace : (∫⁻ x, U (x, x)) ≤ ENNReal.ofReal D)
    (hMass : (∫⁻ x, ENNReal.ofReal (ψ x)) ≤ ENNReal.ofReal A)
    (hrow : ∀ x, (∫⁻ y, U (x, y)) ≤ ENNReal.ofReal (θ * ψ x))
    (hcol : ∀ y, (∫⁻ x, U (x, y)) ≤ ENNReal.ofReal (θ * ψ y))
    (hSmall : ∀ x, θ * ψ x ≤ 1 / 2)
    {ρ : ℝ≥0∞} (hcut : ρ *
      (∫⁻ x, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum b ψ x)) ∂canonicalCutLaw b v T) ≤
        ENNReal.ofReal (Real.exp E)) :
    (2 : ℝ≥0∞)⁻¹ ^ k * (ρ * segmentRingStringCoefficient volume U b.particles k γ) ≤
      (2 : ℝ≥0∞)⁻¹ ^ k * ENNReal.ofReal (Real.exp (D + 2 * M * (θ * A) + E)) := by
  let f (x : Torus b.side) := ENNReal.ofReal (θ * ψ x)
  have hf : Measurable f := (hψ.const_mul θ).ennreal_ofReal
  have hfSmall (x : Torus b.side) : f x ≤ ENNReal.ofReal (1 / 2) :=
    ENNReal.ofReal_le_ofReal (hSmall x)
  have hHalf : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have hGeom : ((1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2))⁻¹ = ENNReal.ofReal 2 := by
    rw [hHalf, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hDouble (x : Torus b.side) :
      ENNReal.ofReal 2 * f x = ENNReal.ofReal ((2 * θ) * ψ x) := by
    dsimp only [f]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  have hfMass : (∫⁻ x, f x) ≤ ENNReal.ofReal (θ * A) := by
    dsimp only [f]
    simp_rw [ENNReal.ofReal_mul hθ]
    rw [lintegral_const_mul _ hψ.ennreal_ofReal]
    exact mul_le_mul' le_rfl hMass
  have hR : (∑' j : ℕ, segmentRingActivity volume U j) ≤
      ENNReal.ofReal (D + 2 * M * (θ * A)) := by
    calc
      _ ≤ (∫⁻ x, U (x, x)) + ENNReal.ofReal M *
          ((1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2))⁻¹ * (∫⁻ x, f x) :=
        tsum_ringActivity_le volume hU hmax hcol hfSmall hf
      _ ≤ ENNReal.ofReal D + ENNReal.ofReal M * ENNReal.ofReal 2 *
          ENNReal.ofReal (θ * A) := by
        rw [hGeom]
        exact add_le_add hTrace (mul_le_mul' le_rfl hfMass)
      _ = _ := by
        rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (mul_nonneg hM (by norm_num)),
          ← ENNReal.ofReal_add hD (by positivity)]
        congr 1
        ring
  have hrowK (x : Torus b.side) :
      (∫⁻ y, stringKernel volume U (x, y)) ≤ ENNReal.ofReal ((2 * θ) * ψ x) := by
    rw [← hDouble x, ← hGeom]
    exact row_stringKernel_le volume hU hrow hfSmall x
  have hcolK (y : Torus b.side) :
      (∫⁻ x, stringKernel volume U (x, y)) ≤ ENNReal.ofReal ((2 * θ) * ψ y) := by
    rw [← hDouble y, ← hGeom]
    exact column_stringKernel_le volume hU hcol hfSmall y
  exact mul_le_mul' le_rfl (canonicalSegmentRingStringCoefficient_le_exp b v T k hU γ hγ g hg
    hdiag hfactorial ψ hψ hψ₀ (by positivity) (by positivity) hR hrowK hcolK hcut)

end
end BoseEinstein.MarkedSegment
