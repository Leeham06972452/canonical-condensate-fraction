import BoseEinstein.CoherentLocalQuartic
import Mathlib.Analysis.Convex.Deriv

/-!
# Canonical slopes from the sharp free energy expansion

Convex secants transfer the expansion of the specific canonical free
energy near a density to the expansion of its derivative.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private theorem scatteringPolynomial_secant_right (b d t : ℝ) (ht : t ≠ 0) :
    (localScatteringPolynomial b (d + t) - localScatteringPolynomial b d) / t =
      2 * (d + b) + t := by
  apply (div_eq_iff ht).2
  simp only [localScatteringPolynomial]
  ring

private theorem scatteringPolynomial_secant_left (b d t : ℝ) (ht : t ≠ 0) :
    (localScatteringPolynomial b d - localScatteringPolynomial b (d - t)) / t =
      2 * (d + b) - t := by
  apply (div_eq_iff ht).2
  simp only [localScatteringPolynomial]
  ring

/-- Pointwise expansions at the center and at each fixed small offset
suffice for the dilute canonical slope limit, including varying centers. -/
theorem tendsto_scaled_deriv_of_localScatteringExpansion {ι : Type*} {l : Filter ι}
    {f : ι → ℝ → ℝ} {s : ι → Set ℝ} {u b P d : ι → ℝ} {b₀ d₀ η : ℝ}
    (hη : 0 < η) (hu : ∀ᶠ i in l, 0 < u i)
    (hb : Tendsto b l (𝓝 b₀)) (hd : Tendsto d l (𝓝 d₀))
    (hf : ∀ᶠ i in l, ConvexOn ℝ (s i) (f i))
    (hD : ∀ᶠ i in l, DifferentiableAt ℝ (f i) (d i))
    (hmem : ∀ t ∈ Ioo (-η) η, ∀ᶠ i in l, d i + t ∈ s i)
    (hF : ∀ t ∈ Ioo (-η) η, Tendsto
      (fun i ↦ (f i (d i + t) + P i) / u i - localScatteringPolynomial (b i) (d i + t))
      l (𝓝 0)) :
    Tendsto (fun i ↦ deriv (f i) (d i) / u i) l (𝓝 (2 * (d₀ + b₀))) := by
  let G (i : ι) (t : ℝ) := (f i (d i + t) + P i) / u i
  have hVal (t : ℝ) (ht : t ∈ Ioo (-η) η) :
      Tendsto (fun i ↦ G i t) l (𝓝 (localScatteringPolynomial b₀ (d₀ + t))) := by
    have hdt := hd.add (tendsto_const_nhds (x := t))
    have hPoly := (tendsto_const_nhds (x := (2 : ℝ)).mul (hdt.pow 2)).sub ((hdt.sub hb).pow 2)
    have hSum := (hF t ht).add hPoly
    rw [zero_add] at hSum
    refine hSum.congr fun i ↦ ?_
    dsimp only [G, localScatteringPolynomial]
    ring
  have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨neg_neg_of_pos hη, hη⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  let t := min (η / 2) (ε / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have htη : t < η := (min_le_left _ _).trans_lt (by linarith)
  have htε : t < ε := (min_le_right _ _).trans_lt (by linarith)
  have hLmem : -t ∈ Ioo (-η) η := ⟨by linarith, by linarith⟩
  have hRmem : t ∈ Ioo (-η) η := ⟨by linarith, htη⟩
  have hL : Tendsto (fun i ↦ (G i 0 - G i (-t)) / t) l (𝓝 (2 * (d₀ + b₀) - t)) := by
    have h := ((hVal 0 h0).sub (hVal (-t) hLmem)).div_const t
    simpa only [add_zero, ← sub_eq_add_neg, scatteringPolynomial_secant_left b₀ d₀ t ht.ne'] using h
  have hR : Tendsto (fun i ↦ (G i t - G i 0) / t) l (𝓝 (2 * (d₀ + b₀) + t)) := by
    have h := ((hVal t hRmem).sub (hVal 0 h0)).div_const t
    simpa only [add_zero, scatteringPolynomial_secant_right b₀ d₀ t ht.ne'] using h
  have hLower := (tendsto_order.1 hL).1 (2 * (d₀ + b₀) - ε) (by linarith)
  have hUpper := (tendsto_order.1 hR).2 (2 * (d₀ + b₀) + ε) (by linarith)
  filter_upwards [hu, hf, hD, hmem 0 h0, hmem (-t) hLmem, hmem t hRmem, hLower, hUpper]
    with i hi hic hid him himL himR hiL hiR
  have him₀ : d i ∈ s i := by simpa only [add_zero] using him
  have hLt : d i + -t < d i := by linarith
  have hRt : d i < d i + t := by linarith
  have hLeft := div_le_div_of_nonneg_right (hic.slope_le_deriv himL him₀ hLt hid) hi.le
  have hRight := div_le_div_of_nonneg_right (hic.deriv_le_slope him₀ himR hRt hid) hi.le
  have hLsec : slope (f i) (d i + -t) (d i) / u i = (G i 0 - G i (-t)) / t := by
    rw [slope_def_field, show d i - (d i + -t) = t by ring]
    simp only [G, add_zero, div_eq_mul_inv]
    ring
  have hRsec : slope (f i) (d i) (d i + t) / u i = (G i t - G i 0) / t := by
    rw [slope_def_field, show d i + t - d i = t by ring]
    simp only [G, add_zero, div_eq_mul_inv]
    ring
  rw [hLsec] at hLeft
  rw [hRsec] at hRight
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hiL, hiR, hLeft, hRight]

end
end BoseEinstein
