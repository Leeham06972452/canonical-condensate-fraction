import BoseEinstein.CanonicalColdMeshBridgeMoment
import BoseEinstein.CanonicalMarkedIrregularMesh

/-! # Short-time oscillation under actual unnormalized torus bridges -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Classical Topology

open private exists_prefixTime_of_le exists_suffixTime_of_le from BoseEinstein.PathCovering
open private bridgeEndpointKernel_add_weight from BoseEinstein.CanonicalColdMeshBridgeMoment

noncomputable section

/-- A projected distance exceeds its cutoff on a pair of times separated
by at most the specified physical duration. -/
def coldArcProjectedOscillation (L : SideLength) (t τ δ : ℝ) : Set (ConfigurationPath 1 L) :=
  {ω | ∃ u v : Time, t * |(u : ℝ) - (v : ℝ)| ≤ τ ∧ δ < torusDistance L (ω u 0) (ω v 0)}

set_option maxHeartbeats 1050000 in
theorem isOpen_coldArcProjectedOscillation (L : SideLength) (t τ δ : ℝ) :
    IsOpen (coldArcProjectedOscillation L t τ δ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ω ⟨u, v, huv, hBad⟩
  have hEval (s : Time) : Continuous (fun ω : ConfigurationPath 1 L ↦ ω s 0) :=
    (continuous_apply 0).comp (continuous_eval_const s)
  have hArg : Continuous (fun ω : ConfigurationPath 1 L ↦ (ω u 0, ω v 0)) := (hEval u).prodMk (hEval v)
  have hDist : Continuous (fun ω : ConfigurationPath 1 L ↦ torusDistance L (ω u 0) (ω v 0)) := by
    apply (torusDistance_continuous_pair L).comp (f := fun p : ConfigurationPath 1 L ↦ (p u 0, p v 0))
    exact hArg
  have hO : IsOpen {x : ConfigurationPath 1 L | δ < torusDistance L (x u 0) (x v 0)} :=
    isOpen_lt continuous_const hDist
  exact mem_of_superset (hO.mem_nhds hBad) (fun _ hp ↦ ⟨u, v, huv, hp⟩)

private theorem coldArcProjectedOscillation_reverse (L : SideLength) (t τ δ : ℝ) (ω : ConfigurationPath 1 L) :
    reverseConfigurationPath 1 L ω ∈ coldArcProjectedOscillation L t τ δ ↔
      ω ∈ coldArcProjectedOscillation L t τ δ := by
  have hTime (a b : Time) : |(reverseTime a : ℝ) - (reverseTime b : ℝ)| = |(a : ℝ) - (b : ℝ)| := by
    change |1 - (a : ℝ) - (1 - (b : ℝ))| = _
    rw [show 1 - (a : ℝ) - (1 - (b : ℝ)) = (b : ℝ) - (a : ℝ) by ring, abs_sub_comm]
  constructor
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨reverseTime a, reverseTime b, by rwa [hTime], hb⟩
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨reverseTime a, reverseTime b, by rwa [hTime], by simpa only [reverseConfigurationPath_apply,
      reverseTime_reverse] using hb⟩

set_option maxHeartbeats 1300000 in
theorem coldArcProjectedOscillation_split (L : SideLength) {t : ℝ} (ht : 0 < t) (τ δ : ℝ)
    (ω : ConfigurationPath 1 L) :
    let u := subperiodCutTime t t ht ht
    ω ∈ coldArcProjectedOscillation L (t + t) τ δ →
      configurationPrefix 1 L u ω ∈ coldArcProjectedOscillation L t τ (δ / 2) ∨
      configurationSuffix 1 L u ω ∈ coldArcProjectedOscillation L t τ (δ / 2) := by
  intro u h
  by_contra hBad
  push Not at hBad
  have hc : (u : ℝ) = 1 / 2 := by
    change t / (t + t) = _
    field_simp; ring
  have hFirst (a b : Time) (ha : a ≤ u) (hb : b ≤ u)
      (hGap : (t + t) * |(a : ℝ) - (b : ℝ)| ≤ τ) :
      torusDistance L (ω a 0) (ω b 0) ≤ δ / 2 := by
    obtain ⟨a', rfl⟩ := exists_prefixTime_of_le u a (subperiodCutTime_pos ht ht) ha
    obtain ⟨b', rfl⟩ := exists_prefixTime_of_le u b (subperiodCutTime_pos ht ht) hb
    change (t + t) * |(u : ℝ) * (a' : ℝ) - (u : ℝ) * (b' : ℝ)| ≤ τ at hGap
    rw [← mul_sub, abs_mul, abs_of_pos (subperiodCutTime_pos ht ht),
      ← mul_assoc, hc, show (t + t) * (1 / 2 : ℝ) = t by ring] at hGap
    exact le_of_not_gt (fun h ↦ hBad.1 ⟨a', b', hGap, h⟩)
  have hSecond (a b : Time) (ha : u ≤ a) (hb : u ≤ b)
      (hGap : (t + t) * |(a : ℝ) - (b : ℝ)| ≤ τ) :
      torusDistance L (ω a 0) (ω b 0) ≤ δ / 2 := by
    obtain ⟨a', rfl⟩ := exists_suffixTime_of_le u a (subperiodCutTime_lt_one ht ht) ha
    obtain ⟨b', rfl⟩ := exists_suffixTime_of_le u b (subperiodCutTime_lt_one ht ht) hb
    change (t + t) * |(u : ℝ) + (1 - (u : ℝ)) * (a' : ℝ) -
      ((u : ℝ) + (1 - (u : ℝ)) * (b' : ℝ))| ≤ τ at hGap
    rw [show (u : ℝ) + (1 - (u : ℝ)) * (a' : ℝ) - ((u : ℝ) + (1 - (u : ℝ)) * (b' : ℝ)) =
      (1 - (u : ℝ)) * ((a' : ℝ) - (b' : ℝ)) by ring,
      abs_mul, abs_of_pos (sub_pos.mpr (subperiodCutTime_lt_one ht ht)), ← mul_assoc, hc,
      show (t + t) * (1 - 1 / 2 : ℝ) = t by ring] at hGap
    exact le_of_not_gt (fun h ↦ hBad.2 ⟨a', b', hGap, h⟩)
  have hOrdered (a b : Time) (hab : a ≤ b) (hGap : (t + t) * |(a : ℝ) - (b : ℝ)| ≤ τ) :
      torusDistance L (ω a 0) (ω b 0) ≤ δ := by
    change (a : ℝ) ≤ b at hab
    have hd : 0 ≤ δ / 2 := by
      have hτ : 0 ≤ τ := (mul_nonneg (by positivity) (abs_nonneg _)).trans hGap
      have ha := hFirst 0 0 (by exact (subperiodCutTime_pos ht ht).le)
        (by exact (subperiodCutTime_pos ht ht).le) (by simpa using hτ)
      exact (Real.sqrt_nonneg _).trans ha
    by_cases h₁ : b ≤ u
    · exact (hFirst a b (hab.trans h₁) h₁ hGap).trans (by linarith)
    by_cases h₂ : u ≤ a
    · exact (hSecond a b h₂ (h₂.trans hab) hGap).trans (by linarith)
    have hu₁ : (a : ℝ) ≤ u := le_of_lt (lt_of_not_ge h₂)
    have hu₂ : (u : ℝ) ≤ b := le_of_lt (lt_of_not_ge h₁)
    have ha : (t + t) * |(a : ℝ) - (u : ℝ)| ≤ τ := by
      apply le_trans _ hGap
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [abs_of_nonpos (sub_nonpos.mpr hu₁), abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith only [hu₂]
    have hb : (t + t) * |(u : ℝ) - (b : ℝ)| ≤ τ := by
      apply le_trans _ hGap
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [abs_of_nonpos (sub_nonpos.mpr hu₂), abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith only [hu₁]
    exact (torusDistance_triangle L (ω a 0) (ω u 0) (ω b 0)).trans
      (by linarith only [hFirst a u hu₁ le_rfl ha, hSecond u b le_rfl hu₂ hb])
  obtain ⟨a, b, hGap, hDist⟩ := h
  rcases le_total a b with hab | hba
  · exact hDist.not_ge (hOrdered a b hab hGap)
  · rw [torusDistance_comm] at hDist
    exact hDist.not_ge (hOrdered b a hba (by rwa [abs_sub_comm]))

set_option maxHeartbeats 1800000 in
/-- The unnormalized pinned oscillation test is bounded by twice the
complementary free heat cap times the short free Wiener exception. -/
theorem bridgeEndpointKernel_coldArcProjectedOscillation_le
    (L : SideLength) {t : ℝ} (ht : 0 < t) (τ δ : ℝ) (K M : ℝ≥0∞)
    (hHeat : ∀ x y, freeTorusHeatKernel L t x y ≤ K)
    (hFree : ∀ X : Configuration (⟨1, L⟩ : Box),
      coordinateWiener 1 {w | freeTrajectory 1 L t w X ∈ coldArcProjectedOscillation L t τ (δ / 2)} ≤ M)
    (e : LabelledEndpoints ⟨1, L⟩) :
    bridgeEndpointKernel ⟨1, L⟩ (t + t)
      ((coldArcProjectedOscillation L (t + t) τ δ).indicator (fun _ ↦ 1)) e ≤ 2 * (K * M) := by
  let b : Box := ⟨1, L⟩
  let u := subperiodCutTime t t ht ht
  let E := coldArcProjectedOscillation L (t + t) τ δ
  let E' := coldArcProjectedOscillation L t τ (δ / 2)
  let f : ConfigurationPath 1 L → ℝ≥0∞ := E'.indicator 1
  let F (ω : ConfigurationPath 1 L) := f (configurationPrefix 1 L u ω)
  let G (ω : ConfigurationPath 1 L) := f (configurationSuffix 1 L u ω)
  have hE' := (isOpen_coldArcProjectedOscillation L t τ (δ / 2)).measurableSet
  have hf : Measurable f := measurable_const.indicator hE'
  have hF : Measurable F := hf.comp (configurationPrefix_continuous 1 L u).measurable
  have hG : Measurable G := hf.comp (configurationSuffix_continuous 1 L u).measurable
  have hPoint (ω : ConfigurationPath 1 L) : E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤ F ω + G ω := by
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]
      rcases coldArcProjectedOscillation_split L ht τ δ ω h with h₁ | h₂
      · change 1 ≤ E'.indicator 1 (configurationPrefix 1 L u ω) + G ω
        rw [indicator_of_mem h₁]
        exact le_self_add
      · change 1 ≤ F ω + E'.indicator 1 (configurationSuffix 1 L u ω)
        rw [indicator_of_mem h₂]
        exact le_add_self
    · rw [indicator_of_notMem h]
      exact zero_le
  have hHeat' (p : LabelledEndpoints b) : bridgeEndpointKernel b t (fun _ ↦ 1) p ≤ K := by
    rw [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one]
    exact hHeat _ _
  have hRow (X : Configuration b) : (∫⁻ Y, bridgeEndpointKernel b t f (X, Y)) ≤ M := by
    rw [lintegral_bridgeEndpointKernel_row_eq_fixedStart b ht hf]
    have hMeas : Measurable (fun w : CoordinatePaths 1 ↦ freeTrajectory 1 L t w X) :=
      (freeTrajectory_continuous 1 L t).measurable.comp (measurable_id.prodMk measurable_const)
    have hSet : MeasurableSet {w : CoordinatePaths 1 | freeTrajectory 1 L t w X ∈ E'} := hMeas hE'
    change (∫⁻ w, ({w : CoordinatePaths 1 | freeTrajectory 1 L t w X ∈ E'}).indicator 1 w
      ∂coordinateWiener 1) ≤ M
    rw [lintegral_indicator_one hSet]
    exact hFree X
  have hRev : f ∘ reverseConfigurationPath 1 L = f := by
    funext ω
    simp only [f, E', Function.comp_apply, indicator, coldArcProjectedOscillation_reverse, Pi.one_apply]
  have hCol (Y : Configuration b) : (∫⁻ X, bridgeEndpointKernel b t f (X, Y)) ≤ M := by
    have h (X : Configuration b) : bridgeEndpointKernel b t f (X, Y) = bridgeEndpointKernel b t f (Y, X) := by
      have h := bridgeEndpointKernel_comp_reverse b t (X, Y) hf
      rwa [hRev] at h
    simp_rw [h]
    exact hRow Y
  have hK (X : Configuration b) : Measurable (fun Y ↦ bridgeEndpointKernel b t f (X, Y)) :=
    (measurable_bridgeEndpointKernel b t hf).comp (measurable_const.prodMk measurable_id)
  have hK' (Y : Configuration b) : Measurable (fun X ↦ bridgeEndpointKernel b t f (X, Y)) :=
    (measurable_bridgeEndpointKernel b t hf).comp (measurable_id.prodMk measurable_const)
  have hLeft : bridgeEndpointKernel b (t + t) F e ≤ K * M := by
    have h : bridgeEndpointKernel b (t + t) F e = ∫⁻ Y,
        bridgeEndpointKernel b t f (e.1, Y) * bridgeEndpointKernel b t (fun _ ↦ 1) (Y, e.2) := by
      simpa only [mul_one] using bridgeEndpointKernel_subperiodCut_product b ht ht e hf
        (w₂ := fun _ ↦ 1) measurable_const
    rw [h]
    exact (lintegral_mono (fun Y ↦ mul_le_mul' le_rfl (hHeat' (Y, e.2)))).trans (by
      rw [lintegral_mul_const _ (hK e.1), mul_comm]
      exact mul_le_mul' le_rfl (hRow e.1))
  have hRight : bridgeEndpointKernel b (t + t) G e ≤ K * M := by
    have h : bridgeEndpointKernel b (t + t) G e = ∫⁻ X,
        bridgeEndpointKernel b t (fun _ ↦ 1) (e.1, X) * bridgeEndpointKernel b t f (X, e.2) := by
      simpa only [one_mul] using bridgeEndpointKernel_subperiodCut_product b ht ht e
        (w₁ := fun _ ↦ 1) measurable_const hf
    rw [h]
    exact (lintegral_mono (fun X ↦ mul_le_mul' (hHeat' (e.1, X)) le_rfl)).trans (by
      rw [lintegral_const_mul _ (hK' e.2)]
      exact mul_le_mul' le_rfl (hCol e.2))
  refine (bridgeEndpointKernel_mono_weight b (t + t) e hPoint).trans ?_
  rw [bridgeEndpointKernel_add_weight b (add_pos ht ht) e hF hG, two_mul]
  exact add_le_add hLeft hRight

end
end BoseEinstein
