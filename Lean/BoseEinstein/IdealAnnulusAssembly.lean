import BoseEinstein.IdealAnnulusLimits
import BoseEinstein.IdealAnnulusEntropy
import BoseEinstein.Rescaling

/-!
# The finite-inverse-temperature upper tail

An entropy bound of smaller order than the rescaled volume supplies the
low-momentum upper-tail estimate in the finite positive inverse-temperature
regime of Section 12. The order of the volume limit and the outer
parameter limit is retained.
-/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

/-- Rescaling the positions and the annulus radii preserves the measured
annular fraction. -/
theorem Occupation.annulusFraction_scaledBox {ρ : ℝ} (hρ : 0 < ρ) (b : Box)
    (n : Occupation b.particles) (r R : ℝ) :
    n.annulusFraction (scaledBox hρ b).side r R =
      n.annulusFraction b.side (r / densityLength ρ) (R / densityLength ρ) := by
  have hℓ := densityLength_pos hρ
  have hr (k : Mode) :
      r ≤ densityLength ρ * momentumNorm b.side k ↔ r / densityLength ρ ≤ momentumNorm b.side k := by
    rw [div_le_iff₀ hℓ, mul_comm (momentumNorm b.side k)]
  have hR (k : Mode) :
      densityLength ρ * momentumNorm b.side k ≤ R ↔ momentumNorm b.side k ≤ R / densityLength ρ := by
    rw [le_div_iff₀ hℓ, mul_comm (momentumNorm b.side k)]
  simp only [Occupation.annulusFraction, Occupation.annulusCount, momentumNorm_scaledBox hρ, hr, hR]

private theorem meanUpperTail_le_of_rescaledIdealReference (law : OccupationLaw) {ρ : ℝ}
    (hρ : 0 < ρ) (b : Box) (T : Temperature) {β m κ r R M η a d : ℝ}
    (hβ : 0 ≤ β) (hm : 0 ≤ m) (hsep : densityLength ρ * κ < r)
    (hη : 0 ≤ η) (ha : 0 < a) (hN : 0 < b.particles)
    (hM : 1 - M ≤ idealFraction ρ T + η) (hthreshold : M * (b.particles : ℝ) ≤ d)
    (href : (idealAnnulusReference (scaledBox hρ b).side hβ hm r R).real
      {n | (∑ k : annulusModes (scaledBox hρ b).side r R, (n k : ℝ)) ≤ d} ≤ Real.exp (-a))
    (hKL : klDiv (measuredModeCountLaw law b T)
      (massiveIdealReference (scaledBox hρ b).side hβ hm) ≠ ⊤) :
    meanUpperTail law ρ b T κ ≤ η +
      ((klDiv (measuredModeCountLaw law b T)
        (massiveIdealReference (scaledBox hρ b).side hβ hm)).toReal + Real.log 2) / a := by
  have hsep' : κ < r / densityLength ρ :=
    (lt_div_iff₀ (densityLength_pos hρ)).2 (by simpa only [mul_comm] using hsep)
  have hbound := measureReal_annulusDeficit_le_of_massiveIdealReference law b T (scaledBox hρ b).side
    hβ hm ha hN hthreshold href hKL
  simp_rw [Occupation.annulusFraction_scaledBox hρ b] at hbound
  exact (meanUpperTail_le_add_annulusEvent law ρ b T hsep' hη hM).trans (add_le_add le_rfl hbound)

/-- The finite positive inverse-temperature case of the momentum upper-tail
argument, assuming subextensive entropy of the measured canonical law
against the massive ideal reference in the successive limits. -/
theorem lowMomentumUpperTail_of_annularEntropy {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (law : OccupationLaw)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (m : ι → ℝ) (hm₀ : ∀ i, 0 ≤ m i) (hm : Tendsto m l (𝓝 0))
    {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 β₀))
    (hEntropy : ∀ τ > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i),
      let B := scaledBox (hρ i) b
      let D := klDiv (measuredModeCountLaw law b (T i)) (massiveIdealReference B.side
        (scaledInverseTemperature_pos (hρ i) (T i)).le (hm₀ i))
      D ≠ ⊤ ∧ D.toReal ≤ τ * B.volume) :
    ∀ η > (0 : ℝ), ∀ᶠ i in l, ∃ κ : PositiveCutoff,
      ∀ᶠ b in thermodynamic (ρ i), meanUpperTail law (ρ i) b (T i) κ.val ≤ η := by
  intro η hη
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  have hpos (i : ι) : 0 < β i := scaledInverseTemperature_pos (hρ i) (T i)
  let q := β₀ / 2
  have hq : 0 < q := half_pos hβ₀
  let bIdeal (β : ℝ) := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
  have hwide := tendsto_idealAnnulusDensity_widening hβ₀
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hwide'⟩ := (hrpos.and
    ((tendsto_order.1 hwide).1 (bIdeal β₀ - η / 8) (by dsimp only [bIdeal]; linarith))).exists
  let R := r⁻¹
  have hR : 0 < R := inv_pos.2 hr
  have hcontinuum := tendsto_idealAnnulusDensity_params (r := r) (R := R)
    hβ₀ le_rfl hr hβ hm (Eventually.of_forall hm₀)
  have hIdeal : Tendsto (fun i ↦ bIdeal (β i)) l (𝓝 (bIdeal β₀)) :=
    tendsto_const_nhds.mul (hβ.rpow_const (.inl hβ₀.ne'))
  have hgap := (tendsto_order.1 (hcontinuum.sub hIdeal)).1 (-(η / 4))
    (show -(η / 4) < idealAnnulusDensity β₀ 0 r R - bIdeal β₀ from by
      change bIdeal β₀ - η / 8 < idealAnnulusDensity β₀ 0 r R at hwide'
      linarith)
  obtain ⟨c, hc, htail⟩ := idealAnnulusReference_exp_lower_tail (δ := η / 8)
    hq hr hR (by positivity)
  let τ := η * c / 4
  have hτ : 0 < τ := div_pos (mul_pos hη hc) (by norm_num)
  filter_upwards [(tendsto_order.1 hβ).1 q (half_lt_self hβ₀), hgap, hEntropy τ hτ] with i hβi hDi hEi
  let B := scaledBox (hρ i)
  let V (b : Box) := (B b).volume
  have hB := tendsto_scaledBox (hρ i)
  let κ : PositiveCutoff := ⟨r / (2 * densityLength (ρ i)), div_pos hr
    (mul_pos (by norm_num) (densityLength_pos (hρ i)))⟩
  refine ⟨κ, ?_⟩
  let M := 1 - idealFraction (ρ i) (T i) - η / 2
  have hMi : M ≤ bIdeal (β i) - η / 2 := by
    have hb := scaledIdealDensity_eq (hρ i) (T i)
    have hbase : 1 - bIdeal (β i) ≤ idealFraction (ρ i) (T i) := by
      change 1 - zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ)) ≤ _
      rw [hb]
      exact le_max_left _ _
    dsimp only [M]
    linarith
  have hMN : Tendsto (fun b : Box ↦ M * (B b).density) (thermodynamic (ρ i)) (𝓝 M) := by
    have hscaled : Tendsto (fun b ↦ (B b).density) (thermodynamic (ρ i)) (𝓝 1) :=
      (tendsto_density_thermodynamic 1).comp hB
    simpa only [mul_one] using ((tendsto_const_nhds (x := M)).mul hscaled)
  have hcount := (tendsto_idealAnnulusMeanCount_per_volume 1 (hpos i) (hm₀ i) hr (R := R)).comp hB
  have hside := (tendsto_side_thermodynamic 1).comp hB
  have hvolume : Tendsto V (thermodynamic (ρ i)) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hside
  filter_upwards [hEi, eventually_particles_pos (hρ i),
    (tendsto_order.1 hMN).2 (M + η / 16) (by linarith),
    (tendsto_order.1 hcount).1 (idealAnnulusDensity (β i) (m i) r R - η / 16) (by linarith),
    (tendsto_atTop.1 hside (2 * Real.pi / R)),
    (tendsto_atTop.1 hvolume (Real.log 2 / τ))] with b hKL hbN hM' hmean hL hV'
  have hV : 0 < V b := (B b).volume_pos
  have hrad : 1 ≤ momentumRadius (B b).side R := by
    rw [momentumRadius, le_div_iff₀ (mul_pos (by norm_num) Real.pi_pos), one_mul]
    exact (div_le_iff₀ hR).1 hL
  let d := idealAnnulusMeanCount (B b).side (β i) (m i) r R - (η / 8) * V b
  have hthreshold : M * (b.particles : ℝ) ≤ d := by
    apply (div_le_div_iff_of_pos_right hV).1
    dsimp only [d]
    rw [sub_div, mul_div_cancel_right₀ _ hV.ne', mul_div_assoc]
    change M * (B b).density ≤ _
    change idealAnnulusDensity (β i) (m i) r R - η / 16 <
      idealAnnulusMeanCount (B b).side (β i) (m i) r R / V b at hmean
    change -(η / 4) < idealAnnulusDensity (β i) (m i) r R - bIdeal (β i) at hDi
    linarith only [hM', hmean, hDi, hMi]
  have hsep : densityLength (ρ i) * κ.val < r := by
    change densityLength (ρ i) * (r / (2 * densityLength (ρ i))) < r
    rw [show densityLength (ρ i) * (r / (2 * densityLength (ρ i))) = r / 2 by
      field_simp [(densityLength_pos (hρ i)).ne']]
    exact half_lt_self hr
  have hbTail : (idealAnnulusReference (B b).side (hpos i).le (hm₀ i) r R).real
      {n | (∑ k : annulusModes (B b).side r R, (n k : ℝ)) ≤ d} ≤ Real.exp (-(c * V b)) := by
    rw [← neg_mul]
    exact htail (B b).side hβi.le (hm₀ i) hrad
  have htransfer := meanUpperTail_le_of_rescaledIdealReference law (hρ i) b (T i)
    (hpos i).le (hm₀ i) hsep (half_pos hη).le (mul_pos hc hV) hbN
    (show 1 - M ≤ idealFraction (ρ i) (T i) + η / 2 by dsimp only [M]; linarith)
    hthreshold hbTail hKL.1
  have hlog : Real.log 2 ≤ τ * V b := by
    exact ((div_le_iff₀ hτ).1 hV').trans_eq (mul_comm _ _)
  refine htransfer.trans ((add_le_add le_rfl
    (div_le_div_of_nonneg_right (add_le_add hKL.2 hlog) (mul_nonneg hc.le hV.le))).trans_eq ?_)
  rw [show τ * V b + τ * V b = η / 2 * (c * V b) by dsimp only [τ]; ring,
    mul_div_cancel_right₀ _ (mul_ne_zero hc.ne' hV.ne')]
  ring

end
end BoseEinstein
