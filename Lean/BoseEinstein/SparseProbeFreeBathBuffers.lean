import BoseEinstein.SparseProbeTiltedBathArcSplit

/-! # Integrating the two free buffers of a tagged bath path -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private map_freePathLaw_split_repack from BoseEinstein.CanonicalMarkedColdArcLaw

noncomputable section

/-- Integrating a free path after the observed segment smears the terminal
variable of the original endpoint weight. -/
def sparseProbeFreeRightBuffer (b : Box) (t : ℝ) (K : LabelledEndpoints b → ℝ≥0∞)
    (e : LabelledEndpoints b) : ℝ≥0∞ :=
  ∫⁻ y, bridgeEndpointKernel b t (fun _ ↦ 1) (e.2, y) * K (e.1, y)

theorem measurable_sparseProbeFreeRightBuffer (b : Box) (t : ℝ)
    {K : LabelledEndpoints b → ℝ≥0∞} (hK : Measurable K) :
    Measurable (sparseProbeFreeRightBuffer b t K) :=
  (((measurable_bridgeEndpointKernel b t measurable_const).comp (measurable_fst.snd.prodMk measurable_snd)).mul
     (hK.comp (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'

/-- The buffer before the observed segment acts on the initial variable. -/
def sparseProbeFreeLeftBuffer (b : Box) (t : ℝ) (K : LabelledEndpoints b → ℝ≥0∞)
    (e : LabelledEndpoints b) : ℝ≥0∞ :=
  sparseProbeFreeRightBuffer b t (K ∘ Prod.swap) e.swap

theorem measurable_sparseProbeFreeLeftBuffer (b : Box) (t : ℝ)
    {K : LabelledEndpoints b → ℝ≥0∞} (hK : Measurable K) :
    Measurable (sparseProbeFreeLeftBuffer b t K) :=
  (measurable_sparseProbeFreeRightBuffer b t (hK.comp measurable_swap)).comp measurable_swap

set_option maxHeartbeats 850000 in
theorem lintegral_sparseProbeFreePath_prefix_buffer (b : Box) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {K : LabelledEndpoints b → ℝ≥0∞} (hK : Measurable K)
    {f : ConfigurationPath b.particles b.side → ℝ≥0∞} (hf : Measurable f) :
    let U := configurationPrefix b.particles b.side (splitTime s t hs ht)
    (∫⁻ ω, f (U ω) * K (pathEndpoints b ω) ∂freePathLaw b.particles b.side (s + t)) =
      ∫⁻ η, f η * sparseProbeFreeRightBuffer b t K (pathEndpoints b η) ∂freePathLaw b.particles b.side s := by
  intro U
  let X := ConfigurationPath b.particles b.side
  let V := configurationSuffix b.particles b.side (splitTime s t hs ht)
  let S (ω : X) := (U ω, V ω)
  let F (p : X × X) := f p.1 * K (p.1 0, p.2 1)
  let G (p : X × CoordinatePaths b.particles) := (p.1, freeTrajectory b.particles b.side t p.2 (p.1 1))
  let B (e : LabelledEndpoints b) := freeWienerEndpointAverage b t (fun _ ↦ 1) (fun q ↦ K (e.1, q.2)) e.2
  have hEval (u : Time) : Measurable (fun ω : X ↦ ω u) := (continuous_eval_const u).measurable
  have hF : Measurable F := (hf.comp measurable_fst).mul (hK.comp
    (((hEval 0).comp measurable_fst).prodMk ((hEval 1).comp measurable_snd)))
  have hS : Measurable S := ((configurationPrefix_continuous _ _ _).prodMk
    (configurationSuffix_continuous _ _ _)).measurable
  have hG : Measurable G := measurable_fst.prodMk ((freeTrajectory_continuous b.particles b.side t).measurable.comp
    (measurable_snd.prodMk ((hEval 1).comp measurable_fst)))
  have hB : Measurable B := by
    let A (p : LabelledEndpoints b × CoordinatePaths b.particles) := freeTrajectory b.particles b.side t p.2 p.1.2
    have hA : Measurable A := (freeTrajectory_continuous b.particles b.side t).measurable.comp
      (measurable_snd.prodMk measurable_fst.snd)
    exact (measurable_const.mul
      (hK.comp (measurable_fst.fst.prodMk ((hEval 1).comp hA)))).lintegral_prod_right'
  have hJ := measurable_sparseProbeFreeRightBuffer b t hK
  have hBJ : B =ᵐ[EndpointVolume b] sparseProbeFreeRightBuffer b t K := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hB hJ)).mpr
    exact Eventually.of_forall (fun x ↦ freeWienerEndpointAverage_eq_kernelRow_ae b ht measurable_const
      (hK.comp (measurable_const.prodMk measurable_snd) : Measurable (fun q : LabelledEndpoints b ↦ K (x, q.2))))
  have hEnd : (freePathLaw b.particles b.side s).map (pathEndpoints b) ≪ EndpointVolume b := by
    have he := weightedEndpointLaw_eq_withDensity b hs (w := fun _ ↦ 1) measurable_const
    rw [withDensity_const, one_smul] at he
    rw [he]
    exact withDensity_absolutelyContinuous _ _
  have hPull := ae_of_ae_map (measurable_pathEndpoints b).aemeasurable (hEnd.ae_le hBJ)
  calc
    _ = ∫⁻ ω, F (S ω) ∂freePathLaw b.particles b.side (s + t) := by
      apply lintegral_congr
      intro ω
      have h₀ : U ω 0 = ω 0 := by simp [U, configurationPrefix]
      have h₁ : V ω 1 = ω 1 := by simp [V, configurationSuffix]
      change f (U ω) * K (ω 0, ω 1) = f (U ω) * K (U ω 0, V ω 1)
      rw [h₀, h₁]
    _ = ∫⁻ p, F (G p) ∂(freePathLaw b.particles b.side s).prod (coordinateWiener b.particles) := by
      rw [← lintegral_map hF hS, show (freePathLaw b.particles b.side (s + t)).map S =
        ((freePathLaw b.particles b.side s).prod (coordinateWiener b.particles)).map G from
        map_freePathLaw_split_repack b hs ht, lintegral_map hF hG]
    _ = ∫⁻ ω, f ω * B (pathEndpoints b ω) ∂freePathLaw b.particles b.side s := by
      have hFG : Measurable (fun p ↦ F (G p)) := hF.comp hG
      rw [lintegral_prod _ hFG.aemeasurable]
      apply lintegral_congr
      intro ω
      let A := fun f ↦ freeTrajectory b.particles b.side t f (ω 1)
      have hA : Measurable A := (freeTrajectory_continuous b.particles b.side t).measurable.comp
        (measurable_id.prodMk measurable_const)
      have hSection : Measurable (fun f ↦ K (ω 0, A f 1)) :=
        hK.comp (measurable_const.prodMk ((hEval 1).comp hA))
      unfold B freeWienerEndpointAverage
      simp only [one_mul]
      exact lintegral_const_mul (f ω) hSection
    _ = _ := lintegral_congr_ae (hPull.mono fun η hη ↦ congrArg (f η * ·) hη)

theorem lintegral_sparseProbeFreePath_suffix_buffer (b : Box) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {K : LabelledEndpoints b → ℝ≥0∞} (hK : Measurable K)
    {f : ConfigurationPath b.particles b.side → ℝ≥0∞} (hf : Measurable f) :
    let V := configurationSuffix b.particles b.side (splitTime s t hs ht)
    (∫⁻ ω, f (V ω) * K (pathEndpoints b ω) ∂freePathLaw b.particles b.side (s + t)) =
      ∫⁻ η, f η * sparseProbeFreeLeftBuffer b s K (pathEndpoints b η) ∂freePathLaw b.particles b.side t := by
  intro V
  let R := reverseConfigurationPath b.particles b.side
  let U := configurationPrefix b.particles b.side (splitTime t s ht hs)
  have hR (k : ℝ) := reverse_freePath_preserving b.particles b.side k
  have hEnds (ω : ConfigurationPath b.particles b.side) : pathEndpoints b (R ω) = (pathEndpoints b ω).swap := by
    change (ω (reverseTime 0), ω (reverseTime 1)) = (ω 1, ω 0)
    rw [reverseTime_zero, reverseTime_one]
  have hV (ω : ConfigurationPath b.particles b.side) : V (R ω) = R (U ω) := by
    apply ContinuousMap.ext
    intro u
    change ω (reverseTime (suffixTime (splitTime s t hs ht) u)) =
      ω (prefixTime (splitTime t s ht hs) (reverseTime u))
    congr 1
    apply Subtype.ext
    change 1 - (s / (s + t) + (1 - s / (s + t)) * (u : ℝ)) = t / (t + s) * (1 - (u : ℝ))
    rw [add_comm t s]
    field_simp [(add_pos hs ht).ne']
    ring
  have hObs : Measurable (fun ω ↦ f (V ω) * K (pathEndpoints b ω)) :=
    (hf.comp (configurationSuffix_continuous _ _ _).measurable).mul (hK.comp (measurable_pathEndpoints b))
  have hSmear : Measurable (fun ω ↦ f (R ω) * sparseProbeFreeRightBuffer b s (K ∘ Prod.swap) (pathEndpoints b ω)) :=
    (hf.comp (hR t).measurable).mul ((measurable_sparseProbeFreeRightBuffer b s
      (hK.comp measurable_swap)).comp (measurable_pathEndpoints b))
  calc
    _ = ∫⁻ ω, f (R (U ω)) * K (pathEndpoints b ω).swap ∂freePathLaw b.particles b.side (t + s) := by
      rw [add_comm t s, ← (hR (s + t)).lintegral_comp hObs]
      exact lintegral_congr fun ω ↦ by change f (V (R ω)) * K (pathEndpoints b (R ω)) = _; rw [hV, hEnds]
    _ = ∫⁻ η, f (R η) * sparseProbeFreeRightBuffer b s (K ∘ Prod.swap) (pathEndpoints b η)
        ∂freePathLaw b.particles b.side t :=
      lintegral_sparseProbeFreePath_prefix_buffer b ht hs (hK.comp measurable_swap) (hf.comp (hR t).measurable)
    _ = _ := by
      rw [← (hR t).lintegral_comp hSmear]
      apply lintegral_congr
      intro ω
      have hTwice : R (R ω) = ω := by
        apply ContinuousMap.ext
        intro u
        change ω (reverseTime (reverseTime u)) = ω u
        simp
      change f (R (R ω)) * sparseProbeFreeRightBuffer b s (K ∘ Prod.swap) (pathEndpoints b (R ω)) = _
      rw [hTwice, hEnds]
      rfl

/-- The middle path after two buffers sees the original endpoint kernel
convolved against free heat kernels in both endpoint variables. -/
theorem lintegral_sparseProbeFreePath_middle_buffers (b : Box) {a s d : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hd : 0 < d) {K : LabelledEndpoints b → ℝ≥0∞} (hK : Measurable K)
    {f : ConfigurationPath b.particles b.side → ℝ≥0∞} (hf : Measurable f) :
    let V := configurationSuffix b.particles b.side (splitTime a (s + d) ha (add_pos hs hd))
    let U := configurationPrefix b.particles b.side (splitTime s d hs hd)
    (∫⁻ ω, f (U (V ω)) * K (pathEndpoints b ω) ∂freePathLaw b.particles b.side (a + (s + d))) =
      ∫⁻ η, f η * sparseProbeFreeRightBuffer b d (sparseProbeFreeLeftBuffer b a K) (pathEndpoints b η)
        ∂freePathLaw b.particles b.side s := by
  intro V U
  have hObs : Measurable (fun ω ↦ f (U ω)) := hf.comp (configurationPrefix_continuous _ _ _).measurable
  rw [lintegral_sparseProbeFreePath_suffix_buffer b ha (add_pos hs hd) hK hObs]
  exact lintegral_sparseProbeFreePath_prefix_buffer b hs hd (measurable_sparseProbeFreeLeftBuffer b a hK) hf

end
end BoseEinstein
