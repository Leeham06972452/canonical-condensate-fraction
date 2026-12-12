import BoseEinstein.ExchangeFillingCostLimitWave
import BoseEinstein.ExchangeFillingPhysicalCollar
import Mathlib.Topology.Compactness.Compact

/-! Coarse exchange filling in the successive volume and dilute limits. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology

noncomputable section

/-- The filling estimate works for any filter, including ordered limits.
The sharp local free-energy lower bound is used only on refinements where
the thermal and output densities converge and the scaled energy is bounded. -/
theorem eventually_exchangeFilling_of_boundedThermalDensity_filter
    {ι : Type*} {F : Filter ι}
    {d input f trialFree trialDensity s b err trialErr shellErr : ι → ℝ}
    {D cost shellCost δ : ℝ}
    (hδ : 0 < δ) (hb : ∀ᶠ i in F, 0 ≤ b i) (hGap : ∀ᶠ i in F, b i + δ ≤ 1)
    (hD : ∀ᶠ i in F, d i ∈ Icc 0 D)
    (hSlope : Tendsto (fun i ↦ s i - 2 * (1 + b i)) F (𝓝 0))
    (hTrialDensity : Tendsto trialDensity F (𝓝 1))
    (hErr : Tendsto err F (𝓝 0)) (hTrialErr : Tendsto trialErr F (𝓝 0))
    (hShellErr : Tendsto shellErr F (𝓝 0))
    (hShell : ∀ᶠ i in F, |d i - input i| ≤ shellCost + shellErr i)
    (hTrial : ∀ᶠ i in F, trialFree i ≤ localScatteringPolynomial (b i) 1 + trialErr i)
    (hBalance : ∀ᶠ i in F, f i - s i * d i ≤ trialFree i - s i * trialDensity i + cost + err i)
    (hLower : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ F → ∀ b₀ d₀ : ℝ,
      Tendsto b (U : Filter ι) (𝓝 b₀) → Tendsto d (U : Filter ι) (𝓝 d₀) →
      (∃ C : ℝ, ∀ᶠ i in (U : Filter ι), f i ≤ C) →
      ∀ ε > 0, ∀ᶠ i in (U : Filter ι), localScatteringPolynomial b₀ d₀ - ε ≤ f i)
    (hCost : cost < (δ / 4) ^ 2) (hShellCost : shellCost < δ / 4) :
    ∀ᶠ i in F, b i + δ / 2 ≤ input i := by
  by_contra hFill
  have hBad : (F ⊓ 𝓟 {i | ¬ b i + δ / 2 ≤ input i}).NeBot :=
    frequently_iff_neBot.mp (not_eventually.mp hFill)
  obtain ⟨U, hU⟩ := exists_ultrafilter_iff.mpr hBad
  have hUF : (U : Filter ι) ≤ F := hU.trans inf_le_left
  have hFail : ∀ᶠ i in (U : Filter ι), ¬ b i + δ / 2 ≤ input i := by
    apply hU.trans inf_le_right
    exact mem_principal_self _
  have hRange : ∀ᶠ i in (U : Filter ι), b i ∈ Icc 0 (1 - δ) := by
    filter_upwards [hb.filter_mono hUF, hGap.filter_mono hUF] with i h₀ h₁
    exact ⟨h₀, by linarith only [h₁]⟩
  obtain ⟨b₀, _, hb₀⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map b) hRange
  obtain ⟨d₀, _, hd₀⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map d) (hD.filter_mono hUF)
  have hbLim : Tendsto b (U : Filter ι) (𝓝 b₀) := hb₀
  have hdLim : Tendsto d (U : Filter ι) (𝓝 d₀) := hd₀
  have hs : Tendsto s (U : Filter ι) (𝓝 (2 * (1 + b₀))) := by
    simpa only [sub_add_cancel, zero_add] using
      (hSlope.mono_left hUF).add ((hbLim.const_add 1).const_mul 2)
  let upper i := localScatteringPolynomial (b i) 1 + trialErr i +
    s i * (d i - trialDensity i) + cost + err i
  let limit := localScatteringPolynomial b₀ 1 + 2 * (1 + b₀) * (d₀ - 1) + cost
  have hPoly : Tendsto (fun i ↦ localScatteringPolynomial (b i) 1) (U : Filter ι)
      (𝓝 (localScatteringPolynomial b₀ 1)) := by
    unfold localScatteringPolynomial
    exact tendsto_const_nhds.sub ((tendsto_const_nhds.sub hbLim).pow 2)
  have hLimit : Tendsto upper (U : Filter ι) (𝓝 limit) := by
    simpa only [upper, limit, add_zero] using
      ((((hPoly.add (hTrialErr.mono_left hUF)).add
        (hs.mul (hdLim.sub (hTrialDensity.mono_left hUF)))).add_const cost).add (hErr.mono_left hUF))
  have hUp : ∀ᶠ i in (U : Filter ι), f i ≤ upper i := by
    filter_upwards [hBalance.filter_mono hUF, hTrial.filter_mono hUF] with i hB hT
    dsimp only [upper]
    linarith only [hB, hT]
  have hCap : ∃ C : ℝ, ∀ᶠ i in (U : Filter ι), f i ≤ C :=
    ⟨limit + 1, hUp.mp ((hLimit.eventually_lt_const (lt_add_one _)).mono fun _ h₁ h₂ ↦ h₂.trans h₁.le)⟩
  have hLow : localScatteringPolynomial b₀ d₀ ≤ limit := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hE := hLower U hUF b₀ d₀ hbLim hdLim hCap ε hε
    have h := ge_of_tendsto hLimit (hE.mp (hUp.mono fun _ h₁ h₂ ↦ h₂.trans h₁))
    linarith only [h]
  have hTaylor : (d₀ - 1) ^ 2 ≤ cost := by
    dsimp only [limit, localScatteringPolynomial] at hLow
    nlinarith only [hLow]
  have hClose : |d₀ - 1| < δ / 4 := by
    have h := hTaylor.trans_lt hCost
    rwa [← sq_abs (d₀ - 1), sq_lt_sq, abs_abs,
      abs_of_nonneg (show 0 ≤ δ / 4 by positivity)] at h
  have hGood : ∀ᶠ i in (U : Filter ι), 1 - δ / 4 < d i :=
    hdLim.eventually_const_lt (by linarith only [(abs_lt.mp hClose).1])
  have hSmall : ∀ᶠ i in (U : Filter ι), shellCost + shellErr i < δ / 4 :=
    (tendsto_const_nhds.add (hShellErr.mono_left hUF)).eventually_lt_const
      (by simpa only [add_zero] using hShellCost)
  have hContra : ∀ᶠ i in (U : Filter ι), False := by
    filter_upwards [hFail, hGap.filter_mono hUF, hShell.filter_mono hUF, hGood, hSmall]
      with i hF hG hS hD' hSmall'
    exact hF (by linarith only [hG, (abs_le.mp hS).2, hD', hSmall'])
  exact (hContra.exists).elim fun _ h ↦ h

end
end BoseEinstein
