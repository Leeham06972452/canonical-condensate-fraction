import BoseEinstein.DeletionTransportEndpointIntensity
import BoseEinstein.DeletionTransportSiteFubini

/-! # The terminal event in the Gibbs coordinate marginal -/

namespace BoseEinstein

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

set_option maxHeartbeats 750000 in
/-- The single-site exclusion bound also holds in the actual Gibbs marginal
after integrating out all other retained positions. -/
theorem deletionGibbsCoordinateMarginal_sub_le
    (μ : Measure X) [IsFiniteMeasure μ] (E : Finset (I × I)) (f : I → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (i : I) {Q : Set X} (hQ : MeasurableSet Q)
    (hBad : MeasurableSet {z : X × X | bad z.1 z.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hNoLoop : ∀ e ∈ E, e.1 ≠ e.2)
    (hf : Integrable (f i) μ) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f i x) (hf₁ : (∫ x, f i x ∂μ) = 1)
    {M v : ℝ} {d : ℕ} (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂μ, f i x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : (deletionIncidentEdges E i).card ≤ d) (hSmall : M * ((d : ℝ) * v) < 1) :
    let ρ := Measure.pi (fun _ : I ↦ μ)
    let W := deletionPositionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1)
    (∀ u, 0 ≤ W u) → Integrable W ρ → (0 < ∫ u, W u ∂ρ) →
    |(ρ.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ W u))).real {u | u i ∈ Q} -
      ∫ x in Q, f i x ∂μ| ≤ M * ((d : ℝ) * v) := by
  intro ρ W hW₀ hWI hZ
  let ε := M * ((d : ℝ) * v)
  let A : Set (I → X) := {u | u i ∈ Q}
  let Z := ∫ u, W u ∂ρ
  let q := ∫ x in Q, f i x ∂μ
  let θ := Measure.pi (fun _ : {j : I // j ≠ i} ↦ μ)
  let ins := deletionSiteInsert (X := X) i
  let B rest := ∫ x, W (ins rest x) ∂μ
  let C rest := ∫ x in Q, W (ins rest x) ∂μ
  have hA : MeasurableSet A := (measurable_pi_apply i) hQ
  have hIB := (measurePreserving_deletionSiteSplit μ i).symm (deletionSiteSplit (X := X) i)
  have hAEquiv (p : ({j : I // j ≠ i} → X) × X) : (deletionSiteSplit i).symm p ∈ A ↔ p.2 ∈ Q := by
    change deletionSiteInsert i p.1 p.2 i ∈ Q ↔ _
    rw [deletionSiteInsert_self]
  have hCInt : Integrable (fun p : ({j : I // j ≠ i} → X) × X ↦ Q.indicator (fun x ↦ W (ins p.1 x)) p.2)
      (θ.prod μ) := by
    have h := hIB.integrable_comp_of_integrable (hWI.indicator hA)
    refine h.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    change A.indicator W ((deletionSiteSplit i).symm p) = Q.indicator (fun x ↦ W (ins p.1 x)) p.2
    by_cases hp : p.2 ∈ Q
    · rw [indicator_of_mem ((hAEquiv p).mpr hp), indicator_of_mem hp]
      rfl
    · rw [indicator_of_notMem (fun h ↦ hp ((hAEquiv p).mp h)), indicator_of_notMem hp]
  have hBInt : Integrable B θ := (hIB.integrable_comp_of_integrable hWI).integral_prod_left
  have hCInt' : Integrable C θ := by
    refine hCInt.integral_prod_left.congr (Filter.Eventually.of_forall fun rest ↦ ?_)
    exact integral_indicator hQ
  have hInt : ∀ᵐ rest ∂θ, Integrable (fun x ↦ W (ins rest x)) μ :=
    (hIB.integrable_comp_of_integrable hWI).prod_right_ae
  have hZB : Z = ∫ rest, B rest ∂θ := integral_deletionSiteInsert μ i hWI
  have hAC : (∫ u in A, W u ∂ρ) = ∫ rest, C rest ∂θ := by
    rw [← integral_indicator hA, integral_deletionSiteInsert μ i (hWI.indicator hA)]
    apply integral_congr_ae
    filter_upwards with rest
    change (∫ x, A.indicator W (ins rest x) ∂μ) = ∫ x in Q, W (ins rest x) ∂μ
    rw [← integral_indicator hQ]
    apply integral_congr_ae
    filter_upwards with x
    have hxA : ins rest x ∈ A ↔ x ∈ Q := hAEquiv (rest, x)
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem (hxA.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (fun h ↦ hx (hxA.mp h)), indicator_of_notMem hx]
  have hErr : ∀ᵐ rest ∂θ, |C rest - q * B rest| ≤ ε * B rest := by
    filter_upwards [hInt] with rest hInt
    have hB₀ : 0 ≤ B rest := integral_nonneg fun _ ↦ hW₀ _
    have hC₀ : 0 ≤ C rest := integral_nonneg fun _ ↦ hW₀ _
    have hCB : C rest ≤ B rest := setIntegral_le_integral hInt (Filter.Eventually.of_forall fun _ ↦ hW₀ _)
    rcases hB₀.eq_or_lt with h₀ | hPos
    · rw [← h₀, le_antisymm (hCB.trans_eq h₀.symm) hC₀]
      simp
    · obtain ⟨x, _⟩ : ∃ x, W (ins rest x) ≠ 0 := by
        by_contra! h
        exact hPos.ne' (by simp [B, h])
      have h := deletionEndpointGibbsSiteMass_sub_le E f bad (deletionSiteInsert i rest x) i Q
        hBad hSym hNoLoop hf hf₀ hf₁ hM₀ hM hv hVol hD hSmall
        (by simpa only [deletionSiteInsert_update] using hPos)
      simp only [deletionEndpointGibbsSiteMass, deletionSiteInsert_update, deletionNormalizedDensity,
        integral_div] at h
      change |C rest / B rest - q| ≤ ε at h
      rw [div_sub' hPos.ne', mul_comm (B rest) q, abs_div, abs_of_pos hPos, div_le_iff₀ hPos] at h
      exact h
  have hCost := integral_mono_ae (hCInt'.sub (hBInt.const_mul q)).abs (hBInt.const_mul ε) hErr
  change (∫ rest, |C rest - q * B rest| ∂θ) ≤ ∫ rest, ε * B rest ∂θ at hCost
  rw [integral_const_mul, ← hZB] at hCost
  have hTriangle := norm_integral_le_integral_norm (μ := θ) (fun rest ↦ C rest - q * B rest)
  simp only [Real.norm_eq_abs] at hTriangle
  rw [integral_sub hCInt' (hBInt.const_mul q), integral_const_mul, ← hZB, ← hAC] at hTriangle
  have hReal : (ρ.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ W u))).real A =
      (∫ u in A, W u ∂ρ) / Z := by
    rw [measureReal_def, withDensity_apply _ hA]
    change (∫⁻ u in A, ENNReal.ofReal (W u / Z) ∂ρ).toReal = _
    rw [
      ← ofReal_integral_eq_lintegral_ofReal (hWI.div_const Z).integrableOn
        (Filter.Eventually.of_forall fun u ↦ div_nonneg (hW₀ u) hZ.le), ENNReal.toReal_ofReal]
    · exact integral_div _ _
    · exact integral_nonneg fun u ↦ div_nonneg (hW₀ u) hZ.le
  change |(ρ.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ W u))).real A - q| ≤ ε
  rw [hReal, div_sub' hZ.ne', mul_comm Z q, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  exact hTriangle.trans hCost

end
end BoseEinstein
