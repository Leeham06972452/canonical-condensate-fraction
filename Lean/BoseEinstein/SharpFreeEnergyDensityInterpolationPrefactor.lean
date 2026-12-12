import BoseEinstein.SharpFreeEnergyDensityInterpolation

/-!
# Removing the scattering trial prefactor

Fix the cutoff outside the dilute and thermodynamic limits. An arbitrarily
small excess in the prefactor suffices for the sharp trial comparison.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- A finite scattering cutoff can make the normalized pair cost
arbitrarily close to the chosen core enlargement. -/
theorem exists_scatteringTrialCutoff {Dmin lam κ : ℝ} (hlam : 1 ≤ lam) (hκ : lam < κ) :
    ∃ D₁ > Dmin, lam < D₁ ∧ lam / (1 - lam / D₁) ∈ Icc 1 κ := by
  have hlam₀ : 0 < lam := zero_lt_one.trans_le hlam
  have hκ₀ : 0 < κ := hlam₀.trans hκ
  let A := κ * lam / (κ - lam)
  let D₁ := max (Dmin + 1) A
  have hA : 0 < A := div_pos (mul_pos hκ₀ hlam₀) (sub_pos.mpr hκ)
  have hD₁ : 0 < D₁ := hA.trans_le (le_max_right _ _)
  have hRatio : lam / D₁ ≤ (κ - lam) / κ := by
    apply (div_le_iff₀ hD₁).2
    calc
      lam = ((κ - lam) / κ) * A := by
        dsimp only [A]
        field_simp [hκ₀.ne', (sub_ne_zero.mpr hκ.ne')]
      _ ≤ ((κ - lam) / κ) * D₁ := mul_le_mul_of_nonneg_left (le_max_right _ _)
        (div_nonneg (sub_nonneg.mpr hκ.le) hκ₀.le)
  have hRatio₁ : lam / D₁ < 1 := hRatio.trans_lt ((div_lt_iff₀ hκ₀).2 (by linarith only [hlam₀]))
  have hDenom : 0 < 1 - lam / D₁ := sub_pos.mpr hRatio₁
  refine ⟨D₁, (show Dmin < Dmin + 1 by linarith).trans_le (le_max_left _ _),
    by simpa only [one_mul] using (div_lt_iff₀ hD₁).mp hRatio₁, ?_, ?_⟩
  · apply (le_div_iff₀ hDenom).2
    have hNonneg := div_nonneg hlam₀.le hD₁.le
    linarith only [hNonneg, hlam]
  · have hMul := (le_div_iff₀ hκ₀).mp hRatio
    apply (div_le_iff₀ hDenom).2
    linarith only [hMul]

/-- First-order upper bounds with a prefactor approaching one imply the
trial premise for the sharp canonical upper bound. The cutoff and prefactor
are fixed before the estimates at each density and error tolerance. -/
theorem hasLocalFockDensityUpperBounds_of_near_unit_prefactor
    {ι : Type*} {l : Filter ι} {v : ι → Interaction} {T : ι → Temperature}
    {u b P d : ι → ℝ} {b₀ d₀ η : ℝ} (hu : ∀ᶠ i in l, 0 < u i)
    (hb : Tendsto b l (𝓝 b₀)) (hd : Tendsto d l (𝓝 d₀))
    (hTrial : ∀ κ > 1, ∃ q ∈ Icc 1 κ, ∀ t ∈ Ioo (-η) η, ∀ δ > 0, ∀ ε > 0,
      ∀ᶠ i in l, HasFockDensityUpperBound (v i) (T i) (d i + t) δ
        (-P i + u i * (q * localScatteringPolynomial (b i) (d i + t) + ε))) :
    HasLocalFockDensityUpperBounds l v T u b P d η := by
  intro t ht δ hδ ε hε
  let J (i : ι) := localScatteringPolynomial (b i) (d i + t)
  let J₀ := localScatteringPolynomial b₀ (d₀ + t)
  let B := |J₀| + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hJB : J₀ < B := (le_abs_self J₀).trans_lt (by dsimp only [B]; linarith)
  have hD := hd.add (tendsto_const_nhds (x := t))
  have hJ : Tendsto J l (𝓝 J₀) := by
    exact ((tendsto_const_nhds (x := (2 : ℝ))).mul (hD.pow 2)).sub ((hD.sub hb).pow 2)
  let κ := 1 + ε / (2 * B)
  have hκ : 1 < κ := lt_add_of_pos_right _ (div_pos hε (by positivity))
  obtain ⟨q, hq, hqTrial⟩ := hTrial κ hκ
  have hκB : (κ - 1) * B = ε / 2 := by
    dsimp only [κ]
    field_simp [hB.ne']
    ring
  filter_upwards [hu, (tendsto_order.1 hJ).2 B hJB, hqTrial t ht δ hδ (ε / 2) (half_pos hε)]
    with i hi hJi hTrialᵢ
  have hErr : (q - 1) * J i ≤ ε / 2 := calc
    _ ≤ (q - 1) * B := mul_le_mul_of_nonneg_left hJi.le (sub_nonneg.mpr hq.1)
    _ ≤ (κ - 1) * B := mul_le_mul_of_nonneg_right (sub_le_sub_right hq.2 _) hB.le
    _ = _ := hκB
  intro R
  obtain ⟨L, s, hL, hE, hMean, hF⟩ := hTrialᵢ R
  refine ⟨L, s, hL, hE, hMean, hF.trans ?_⟩
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hi.le
  change q * J i + ε / 2 ≤ J i + ε
  linarith only [hErr]

end
end BoseEinstein
