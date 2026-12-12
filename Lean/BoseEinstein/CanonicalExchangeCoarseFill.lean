import BoseEinstein.CoherentLocalQuartic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic

/-!
# Density lower bound from the exchanged free energy

The local equilibrium lower bound applies along subsequences with convergent
density. The auxiliary trial comparison and the exact tangent remainder
exclude every bounded-density subsequence that stays away from density one.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The upper bound for the exchanged auxiliary free energy forces its
density to stay within every radius whose square exceeds the residual cost.
Both free energies are measured relative to the thermal pressure and divided
by the dilute parameter. The coefficient `s` is the slope in the same units. -/
theorem eventually_localExchange_auxiliaryDensity_close
    {d f s b err : ℕ → ℝ} {b₀ D cost radius : ℝ}
    (hD : ∀ᶠ n in atTop, d n ∈ Icc 0 D)
    (hb : Tendsto b atTop (𝓝 b₀))
    (hs : Tendsto s atTop (𝓝 (2 * (1 + b₀))))
    (herr : Tendsto err atTop (𝓝 0))
    (hUpper : ∀ᶠ n in atTop,
      f n - s n * d n ≤ localScatteringPolynomial (b n) 1 - s n + cost + err n)
    (hLower : ∀ (φ : ℕ → ℕ) (d₀ : ℝ), StrictMono φ →
      Tendsto (d ∘ φ) atTop (𝓝 d₀) →
      ∀ ε > 0, ∀ᶠ n in atTop, localScatteringPolynomial b₀ d₀ - ε ≤ f (φ n))
    (hradius : 0 < radius) (hcost : cost < radius ^ 2) :
    ∀ᶠ n in atTop, |d n - 1| < radius := by
  by_contra hClose
  have hBad : ∃ᶠ n in atTop, d n ∈ Icc (0 : ℝ) D ∩ {x | radius ≤ |x - 1|} := by
    have hFreq : ∃ᶠ n in atTop, radius ≤ |d n - 1| := by
      simpa only [Filter.Frequently, not_le] using hClose
    exact (hFreq.and_eventually hD).mono fun _ h ↦ ⟨h.2, h.1⟩
  have hClosed : IsClosed {x : ℝ | radius ≤ |x - 1|} :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)
  obtain ⟨d₀, hd₀, φ, hφ, hdφ⟩ := (isCompact_Icc.inter_right hClosed).tendsto_subseq' hBad
  let ε := (radius ^ 2 - cost) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hfb : Tendsto (fun n ↦ localScatteringPolynomial (b (φ n)) 1) atTop
      (𝓝 (localScatteringPolynomial b₀ 1)) := by
    unfold localScatteringPolynomial
    exact tendsto_const_nhds.sub ((tendsto_const_nhds.sub (hb.comp hφ.tendsto_atTop)).pow 2)
  have hsf := hs.comp hφ.tendsto_atTop
  have hUp := (((hfb.sub hsf).add_const cost).add (herr.comp hφ.tendsto_atTop)).add (hsf.mul hdφ)
  have hLim : localScatteringPolynomial b₀ d₀ - ε ≤
      localScatteringPolynomial b₀ 1 - 2 * (1 + b₀) + cost + 0 + (2 * (1 + b₀)) * d₀ := by
    apply ge_of_tendsto hUp
    filter_upwards [hLower φ d₀ hφ hdφ ε hε, hφ.tendsto_atTop.eventually hUpper] with n hL hU
    dsimp only [Function.comp_apply]
    linarith only [hL, hU]
  have hSq : (d₀ - 1) ^ 2 ≤ cost + ε := by
    unfold localScatteringPolynomial at hLim
    linarith only [hLim]
  have hBadSq : radius ^ 2 ≤ (d₀ - 1) ^ 2 := by
    rw [← sq_abs (d₀ - 1)]
    exact pow_le_pow_left₀ hradius.le hd₀.2 2
  dsimp [ε] at hSq
  linarith only [hSq, hBadSq, hcost]

/-- Quantitative coarse filling after the auxiliary density comparison.
The shell estimate is in units of the total volume of the tested boxes. -/
theorem eventually_localExchange_fill
    {d input f s b err shellErr : ℕ → ℝ} {b₀ D A C δ : ℝ}
    (hδ : 0 < δ)
    (hGap : ∀ᶠ n in atTop, b n + δ ≤ 1)
    (hD : ∀ᶠ n in atTop, d n ∈ Icc 0 D)
    (hb : Tendsto b atTop (𝓝 b₀))
    (hs : Tendsto s atTop (𝓝 (2 * (1 + b₀))))
    (herr : Tendsto err atTop (𝓝 0)) (hShellErr : Tendsto shellErr atTop (𝓝 0))
    (hShell : ∀ᶠ n in atTop, |d n - input n| ≤ C / A + shellErr n)
    (hUpper : ∀ᶠ n in atTop,
      f n - s n * d n ≤ localScatteringPolynomial (b n) 1 - s n + C / A + err n)
    (hLower : ∀ (φ : ℕ → ℕ) (d₀ : ℝ), StrictMono φ →
      Tendsto (d ∘ φ) atTop (𝓝 d₀) →
      ∀ ε > 0, ∀ᶠ n in atTop, localScatteringPolynomial b₀ d₀ - ε ≤ f (φ n))
    (hCost : C / A < (δ / 4) ^ 2)
    (hShellCost : C / A < δ / 4) :
    ∀ᶠ n in atTop, b n + δ / 2 ≤ input n := by
  have hClose :=
    eventually_localExchange_auxiliaryDensity_close hD hb hs herr hUpper hLower (by positivity) hCost
  have hShellSmall : ∀ᶠ n in atTop, C / A + shellErr n < δ / 4 := by
    apply (tendsto_const_nhds.add hShellErr).eventually_lt_const
    simpa only [add_zero] using hShellCost
  filter_upwards [hGap, hShell, hClose, hShellSmall] with n hG hS hCl hSmall
  have hInput : 1 - δ / 2 < input n := by
    linarith only [(abs_lt.mp hCl).1, (abs_le.mp hS).2, hSmall]
  linarith only [hInput, hG]

end
end BoseEinstein


