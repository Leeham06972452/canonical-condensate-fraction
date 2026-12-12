import BoseEinstein.CanonicalMarkedColdEndpointMajorant
import BoseEinstein.SoftPathSplit

/-! # Interaction removal for canonical subperiod arcs

The split law and the positive endpoint comparison hold for both bounded
repulsions and hard spheres. The bath travels with its original interaction
during the observed interval, and the entire sector evolves with its original
interaction during the complementary interval.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private map_freePathLaw_split_repack from BoseEinstein.CanonicalMarkedColdArcLaw
open private hardSpherePathWeight_splitTime from BoseEinstein.HardSphereBufferComposition
open private measurable_segmentWeightProduct from BoseEinstein.MarkedSegmentCanonicalDomination

noncomputable section

set_option maxHeartbeats 1200000 in
private theorem lintegral_freePathLaw_prefix_complement (b : Box) (v : Interaction) {s t h : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) {f : ConfigurationPath b.particles b.side → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ ω, interactionPathWeight b v (s + t) ω *
        (ENNReal.ofReal (symmetrizedHeatKernel b v h (pathEndpoints b ω)) *
          f (configurationPrefix b.particles b.side (splitTime s t hs ht) ω))
        ∂freePathLaw b.particles b.side (s + t)) =
      ∫⁻ ω, interactionPathWeight b v s ω *
        (ENNReal.ofReal (symmetrizedHeatKernel b v (t + h) (ω 1, ω 0)) * f ω)
        ∂freePathLaw b.particles b.side s := by

  let P := ConfigurationPath b.particles b.side
  let u := splitTime s t hs ht
  let W := coordinateWiener b.particles
  let μ := (volume : Measure (Configuration b))
  let w (d : ℝ) := interactionPathWeight b v d
  let K := bridgeEndpointKernel b t (w t)
  let B (d : ℝ) (p : LabelledEndpoints b) := ENNReal.ofReal (symmetrizedHeatKernel b v d p)
  let D (p : LabelledEndpoints b) := freeWienerEndpointAverage b t (w t) (fun q ↦ B h (p.1, q.2)) p.2
  let M (p : LabelledEndpoints b) := ∫⁻ Z, K (p.2, Z) * B h (p.1, Z)
  let R (ω : P) := pathEndpoints b ω
  let F (p : P × P) := (w s p.1 * f p.1) * (w t p.2 * B h (p.1 0, p.2 1))
  let G (p : P × CoordinatePaths b.particles) := (p.1, freeTrajectory b.particles b.side t p.2 (p.1 1))
  have hw (d : ℝ) : Measurable (w d) := measurable_interactionPathWeight b v d
  have hB (d : ℝ) : Measurable (B d) := (measurable_symmetrizedHeatKernel b v d).ennreal_ofReal
  have hK : Measurable K := measurable_bridgeEndpointKernel b t (hw t)
  have hv (i : Time) : Measurable (fun ω : P ↦ ω i) := (continuous_eval_const i).measurable
  have hR : Measurable R := measurable_pathEndpoints b
  have hF : Measurable F := ((hw s).mul hf).comp measurable_fst |>.mul
    (((hw t).comp measurable_snd).mul ((hB h).comp ((hv 0).comp measurable_fst |>.prodMk ((hv 1).comp measurable_snd))))
  have hG : Measurable G := measurable_fst.prodMk ((freeTrajectory_continuous b.particles b.side t).measurable.comp
    (measurable_snd.prodMk ((hv 1).comp measurable_fst)))
  have hMeasD : Measurable D := by
    let S (p : LabelledEndpoints b × CoordinatePaths b.particles) := freeTrajectory b.particles b.side t p.2 p.1.2
    have hS : Measurable S := (freeTrajectory_continuous b.particles b.side t).measurable.comp
      (measurable_snd.prodMk measurable_fst.snd)
    exact ((hw t).comp hS |>.mul ((hB h).comp (measurable_fst.fst.prodMk ((hv 1).comp hS)))).lintegral_prod_right'
  have hMeasM : Measurable M :=
    ((hK.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      ((hB h).comp (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'
  have hDM : D =ᵐ[EndpointVolume b] M := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hMeasD hMeasM)).mpr
    exact Eventually.of_forall (fun X ↦ freeWienerEndpointAverage_eq_kernelRow_ae b ht (hw t)
      ((hB h).comp (measurable_const.prodMk measurable_snd) : Measurable (fun q : LabelledEndpoints b ↦ B h (X, q.2))))
  have hMB : M =ᵐ[EndpointVolume b] fun p ↦ B (t + h) (p.2, p.1) := by
    have hSwap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
    filter_upwards [hSwap.ae (ofReal_symmetrizedHeatKernel_add_ae_labelled_left b v ht hh)] with p hp
    exact hp.symm
  have hEnd : (freePathLaw b.particles b.side s).map R ≪ EndpointVolume b := by
    have he := weightedEndpointLaw_eq_withDensity b hs (w := fun _ ↦ 1) measurable_const
    rw [withDensity_const, one_smul] at he
    rw [show R = pathEndpoints b from rfl, he]
    exact withDensity_absolutelyContinuous _ _
  have hPull := ae_of_ae_map hR.aemeasurable (hEnd.ae_le (hDM.trans hMB))
  let split := fun ω ↦ (configurationPrefix b.particles b.side u ω, configurationSuffix b.particles b.side u ω)
  have hSplit : Measurable split := ((configurationPrefix_continuous b.particles b.side u).prodMk
    (configurationSuffix_continuous b.particles b.side u)).measurable
  calc
    _ = ∫⁻ ω, F (split ω) ∂freePathLaw b.particles b.side (s + t) := by
      apply lintegral_congr
      intro ω
      have h₀ : (split ω).1 0 = ω 0 := by simp [split, configurationPrefix]
      have h₁ : (split ω).2 1 = ω 1 := by simp [split, configurationSuffix]
      change w (s + t) ω * (B h (R ω) * f (split ω).1) = _
      have hWeight : w (s + t) ω = w s (split ω).1 * w t (split ω).2 :=
        by
          cases v with
          | bounded v =>
            simp only [w, interactionPathWeight, softPathWeight_split b v s t hs ht,
              ENNReal.ofReal_mul (softPathWeight_pos ..).le, split, u]
          | hardSphere a =>
            exact congrFun (hardSpherePathWeight_splitTime b a hs ht) ω
      rw [hWeight]
      dsimp only [F, R, pathEndpoints]
      rw [h₀, h₁]
      ac_rfl
    _ = ∫⁻ p, F (G p) ∂(freePathLaw b.particles b.side s).prod W := by
      rw [← lintegral_map hF hSplit, show (freePathLaw b.particles b.side (s + t)).map split =
        ((freePathLaw b.particles b.side s).prod W).map G from map_freePathLaw_split_repack b hs ht, lintegral_map hF hG]
    _ = ∫⁻ ω, (w s ω * f ω) * D (R ω) ∂freePathLaw b.particles b.side s := by
      have hProd := lintegral_prod (μ := freePathLaw b.particles b.side s) (ν := W) (fun p ↦ F (G p))
        (show AEMeasurable (fun p ↦ F (G p)) _ from (hF.comp hG).aemeasurable)
      rw [hProd]
      apply lintegral_congr
      intro ω
      let V := fun p ↦ freeTrajectory b.particles b.side t p (ω 1)
      have hV : Measurable V := (freeTrajectory_continuous b.particles b.side t).measurable.comp
        (measurable_id.prodMk measurable_const)
      have hQV : Measurable (fun p ↦ w t (V p) * B h (ω 0, V p 1)) :=
        ((hw t).comp hV).mul ((hB h).comp (measurable_const.prodMk ((hv 1).comp hV)))
      exact lintegral_const_mul (μ := W) (w s ω * f ω) hQV
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hPull] with ω hω
      rw [hω]
      change (w s ω * f ω) * B (t + h) (ω 1, ω 0) = w s ω * (B (t + h) (ω 1, ω 0) * f ω)
      ac_rfl

/-- The exact canonical density of a short arm. Its remaining interaction
occurs during the arm itself and its complementary factor is the bosonic
heat kernel for the rest of the period. -/
def canonicalSubperiodArcDensity (b : Box) (v : Interaction) (T : Temperature) (s : ℝ)
    (ω : ConfigurationPath b.particles b.side) : ℝ≥0∞ :=
  (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
    (interactionPathWeight b v s ω *
      ENNReal.ofReal (symmetrizedHeatKernel b v (T.val⁻¹ - s) (ω 1, ω 0)))

theorem measurable_canonicalSubperiodArcDensity (b : Box) (v : Interaction) (T : Temperature) (s : ℝ) :
    Measurable (canonicalSubperiodArcDensity b v T s) :=
  ((measurable_interactionPathWeight b v s).mul
    ((measurable_symmetrizedHeatKernel b v (T.val⁻¹ - s)).ennreal_ofReal.comp
      ((continuous_eval_const (1 : Time)).measurable.prodMk (continuous_eval_const (0 : Time)).measurable))).const_mul _

theorem map_canonicalHalfPathMeasure_subperiodPrefix_eq_withDensity (b : Box) (v : Interaction)
    (T : Temperature) (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) :
    (canonicalHalfPathMeasure b v T).map
      (configurationPrefix b.particles b.side (canonicalColdArmClock T s hs hShort)) =
      (freePathLaw b.particles b.side s).withDensity (canonicalSubperiodArcDensity b v T s) := by
  refine Measure.ext_of_lintegral _ (fun f hf ↦ ?_)
  let h := T.val⁻¹ / 2
  let t := h - s
  have hh : 0 < h := hs.trans hShort
  have ht : 0 < t := sub_pos.mpr hShort
  let u := canonicalColdArmClock T s hs hShort
  let P := configurationPrefix b.particles b.side u
  let z := (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹
  have hTime : s + t = h := by dsimp only [t]; ring
  have hRest : t + h = T.val⁻¹ - s := by dsimp only [t, h]; ring
  have hPrefix := (configurationPrefix_continuous b.particles b.side u).measurable
  have hDensity : Measurable (canonicalHalfPathDensity b v T) :=
    ((measurable_interactionPathWeight b v h).mul
      ((measurable_symmetrizedHeatKernel b v h).ennreal_ofReal.comp (measurable_pathEndpoints b))).const_mul _
  change (∫⁻ ω, f ω ∂(canonicalHalfPathMeasure b v T).map P) =
    ∫⁻ ω, f ω ∂(freePathLaw b.particles b.side s).withDensity (canonicalSubperiodArcDensity b v T s)
  rw [lintegral_map hf hPrefix, canonicalHalfPathMeasure_eq_withDensity]
  have hfP : Measurable (fun ω ↦ f (P ω)) := hf.comp hPrefix
  rw [lintegral_withDensity_eq_lintegral_mul _ hDensity hfP,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_canonicalSubperiodArcDensity b v T s) hf]
  have hEq := lintegral_freePathLaw_prefix_complement b v hs ht hh hf
  change (∫⁻ ω, interactionPathWeight b v (s + t) ω *
      (ENNReal.ofReal (symmetrizedHeatKernel b v h (pathEndpoints b ω)) * f (P ω))
      ∂freePathLaw b.particles b.side (s + t)) = _ at hEq
  rw [hTime, hRest] at hEq
  simp only [Pi.mul_apply, canonicalHalfPathDensity, canonicalSubperiodArcDensity, mul_assoc]
  change (∫⁻ ω, z * (interactionPathWeight b v h ω *
      (ENNReal.ofReal (symmetrizedHeatKernel b v h (pathEndpoints b ω)) * f (P ω)))
      ∂freePathLaw b.particles b.side h) = _
  have hRight : Measurable (fun ω ↦ interactionPathWeight b v s ω *
      (ENNReal.ofReal (symmetrizedHeatKernel b v (T.val⁻¹ - s) (ω 1, ω 0)) * f ω)) :=
    (measurable_interactionPathWeight b v s).mul
      (((measurable_symmetrizedHeatKernel b v _).ennreal_ofReal.comp
        ((continuous_eval_const (1 : Time)).measurable.prodMk (continuous_eval_const (0 : Time)).measurable)).mul hf)
  have hLeft : Measurable (fun ω ↦ interactionPathWeight b v h ω *
      (ENNReal.ofReal (symmetrizedHeatKernel b v h (pathEndpoints b ω)) * f (P ω))) :=
    (measurable_interactionPathWeight b v h).mul
      (((measurable_symmetrizedHeatKernel b v h).ennreal_ofReal.comp
        (measurable_pathEndpoints b)).mul (hf.comp hPrefix))
  rw [lintegral_const_mul _ hLeft, lintegral_const_mul _ hRight, hEq]

/-- Bath weights on the observed interval after removing all interactions
incident to the selected labels. The complementary bosonic kernel still
evolves the full particle sector. -/
def canonicalSubperiodRemovedArcKernel (b : Box) (m k : ℕ) (v : Interaction)
    (t rest : ℝ) (p : LabelledEndpoints (b.withParticles k)) : ℝ≥0∞ :=
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let join := fun X Y ↦ joinConfiguration m k b.side (X, Y)
  ∫⁻ q, bridgeEndpointKernel A t (interactionPathWeight A v t) q *
    ENNReal.ofReal (symmetrizedHeatKernel B v rest (join q.2 p.2, join q.1 p.1)) ∂EndpointVolume A

theorem canonicalSubperiodRemovedArcKernel_hardSphere (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) (s rest : ℝ) :
    canonicalSubperiodRemovedArcKernel b m k (.hardSphere a) s rest =
      canonicalColdRemovedArcKernel b m k a s rest := rfl

theorem measurable_canonicalSubperiodRemovedArcKernel (b : Box) (m k : ℕ) (v : Interaction)
    (t rest : ℝ) : Measurable (canonicalSubperiodRemovedArcKernel b m k v t rest) := by
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  have hJoin : Measurable (joinConfiguration m k b.side) :=
    (joinConfiguration_continuous m k b.side).measurable
  have hK : Measurable (bridgeEndpointKernel A t (interactionPathWeight A v t)) :=
    measurable_bridgeEndpointKernel A t (measurable_interactionPathWeight A v t)
  have hS := (measurable_symmetrizedHeatKernel B v rest).ennreal_ofReal
  exact ((hK.comp measurable_snd).mul (hS.comp
    ((hJoin.comp (measurable_snd.snd.prodMk measurable_fst.snd)).prodMk
      (hJoin.comp (measurable_snd.fst.prodMk measurable_fst.fst))))).lintegral_prod_right'

/-- At fixed durations and particle numbers the bound is uniform in the
repulsion, including the heights of bounded approximations. -/
theorem canonicalSubperiodRemovedArcKernel_uniform_bound (b : Box) (m k : ℕ)
    {s rest : ℝ} (hs : 0 < s) (hRest : 0 < rest) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ v p, canonicalSubperiodRemovedArcKernel b m k v s rest p ≤ C := by
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let μ := EndpointVolume A
  obtain ⟨C₁, hC₁, hFreeA⟩ := bridgeEndpointKernel_bounded A hs
    (fun _ ↦ le_rfl (a := (1 : ℝ≥0∞)))
  obtain ⟨C₂, hC₂, hFreeB⟩ := bridgeEndpointKernel_bounded B hRest
    (fun _ ↦ le_rfl (a := (1 : ℝ≥0∞)))
  have hBath (v : Interaction) (q : LabelledEndpoints A) :
      bridgeEndpointKernel A s (interactionPathWeight A v s) q ≤ C₁ :=
    (bridgeEndpointKernel_mono_weight A s q (interactionPathWeight_le_one A v hs.le)).trans (hFreeA q)
  have hFull (v : Interaction) (p : LabelledEndpoints B) :
      interactionKernel B v rest p ≤ C₂.toReal := by
    exact ENNReal.toReal_mono hC₂
      ((bridgeEndpointKernel_mono_weight B rest p (interactionPathWeight_le_one B v hRest.le)).trans (hFreeB p))
  let M := (B.particles.factorial : ℝ)⁻¹ * ∑ _ : Equiv.Perm (Fin B.particles), C₂.toReal
  have hSym (v : Interaction) (p : LabelledEndpoints B) : symmetrizedHeatKernel B v rest p ≤ M :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ ↦ hFull v (p.1, relabelConfiguration B σ p.2)))
      (by positivity)
  refine ⟨(C₁ * ENNReal.ofReal M) * μ univ, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hC₁ ENNReal.ofReal_ne_top) (measure_ne_top μ _), fun v p ↦ ?_⟩
  calc
    _ ≤ ∫⁻ _ : LabelledEndpoints A, C₁ * ENNReal.ofReal M ∂μ :=
      lintegral_mono (fun q ↦ mul_le_mul' (hBath v q) (ENNReal.ofReal_le_ofReal (hSym v _)))
    _ = _ := lintegral_const _

theorem integrable_canonicalSubperiodRemovedArcKernel_toComplex (b : Box) (m k : ℕ)
    (v : Interaction) {s rest : ℝ} (hs : 0 < s) (hRest : 0 < rest) :
    Integrable (fun p ↦ ((canonicalSubperiodRemovedArcKernel b m k v s rest p).toReal : ℂ))
      (EndpointVolume (b.withParticles k)) := by
  obtain ⟨C, hC, hBound⟩ := canonicalSubperiodRemovedArcKernel_uniform_bound b m k hs hRest
  apply (integrable_const C.toReal).mono'
    (Complex.continuous_ofReal.measurable.comp
      (measurable_canonicalSubperiodRemovedArcKernel b m k v s rest).ennreal_toReal).aestronglyMeasurable
  exact Eventually.of_forall (fun p ↦ by
    change ‖((canonicalSubperiodRemovedArcKernel b m k v s rest p).toReal : ℂ)‖ ≤ C.toReal
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hC (hBound v p))

/-- The unnormalized removed-arc integral is Lipschitz in its endpoint
test in the volume L¹ norm, with a single constant for all interactions. -/
theorem canonicalSubperiodRemovedArcKernel_integral_sub_bound (b : Box) (m k : ℕ)
    {s rest : ℝ} (hs : 0 < s) (hRest : 0 < rest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Interaction)
      (f g : LabelledEndpoints (b.withParticles k) → ℂ),
      Integrable f (EndpointVolume (b.withParticles k)) →
      Integrable g (EndpointVolume (b.withParticles k)) →
      ‖(∫ p, (canonicalSubperiodRemovedArcKernel b m k v s rest p).toReal • f p
          ∂EndpointVolume (b.withParticles k)) -
        (∫ p, (canonicalSubperiodRemovedArcKernel b m k v s rest p).toReal • g p
          ∂EndpointVolume (b.withParticles k))‖ ≤
        C * ∫ p, ‖f p - g p‖ ∂EndpointVolume (b.withParticles k) := by
  obtain ⟨C, hC, hBound⟩ := canonicalSubperiodRemovedArcKernel_uniform_bound b m k hs hRest
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun v f g hf hg ↦ ?_⟩
  let μ := EndpointVolume (b.withParticles k)
  let K := fun p ↦ (canonicalSubperiodRemovedArcKernel b m k v s rest p).toReal
  have hK : Measurable K := (measurable_canonicalSubperiodRemovedArcKernel b m k v s rest).ennreal_toReal
  have hNorm (u : LabelledEndpoints (b.withParticles k) → ℂ) (p : LabelledEndpoints (b.withParticles k)) :
      ‖K p • u p‖ ≤ C.toReal * ‖u p‖ := by
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hC (hBound v p)) (norm_nonneg _)
  have hInt (u : LabelledEndpoints (b.withParticles k) → ℂ) (hu : Integrable u μ) :
      Integrable (fun p ↦ K p • u p) μ :=
    (hu.norm.const_mul C.toReal).mono' (hK.aestronglyMeasurable.smul hu.aestronglyMeasurable)
      (Eventually.of_forall (hNorm u))
  change ‖(∫ p, K p • f p ∂μ) - (∫ p, K p • g p ∂μ)‖ ≤ _
  rw [← integral_sub (hInt f hf) (hInt g hg)]
  simp only [← smul_sub]
  calc
    _ ≤ ∫ p, ‖K p • (f p - g p)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, C.toReal * ‖f p - g p‖ ∂μ :=
      integral_mono (hInt (f - g) (hf.sub hg)).norm ((hf.sub hg).norm.const_mul C.toReal) (hNorm (f - g))
    _ = _ := integral_const_mul _ _

set_option maxHeartbeats 1400000 in
/-- The normalized ordered factorial moment of physical short arcs is
bounded by the free observed paths tested against the explicit removed-arc
kernel with complementary duration `β-s`. -/
theorem lintegral_canonicalSubperiodArmFactorialPathMeasure_le_removedArcKernel
    (b : Box) (m k : ℕ) (v : Interaction) (T : Temperature) (s : ℝ)
    (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {f : ConfigurationPath k b.side → ℝ≥0∞} (hf : Measurable f) :
    let B := b.withParticles (m + k)
    let z := (ENNReal.ofReal (interactionPartitionFunction B v T))⁻¹
    (∫⁻ η, f η ∂canonicalColdArmFactorialPathMeasure B v T s hs hShort k) ≤
      ((B.particles.descFactorial k : ℝ≥0∞) * z) * ∫⁻ η,
        canonicalSubperiodRemovedArcKernel b m k v s (T.val⁻¹ - s) (pathEndpoints (b.withParticles k) η) * f η
          ∂freePathLaw k b.side s := by
  intro B z
  let A := b.withParticles m
  let C := b.withParticles k

  let rest := T.val⁻¹ - s
  let I : Fin m ↪ Fin B.particles := ⟨Fin.castAdd k, fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin (m + k) ↦ i.val) h)⟩
  let J : Fin k ↪ Fin B.particles := ⟨Fin.natAdd m, Fin.natAdd_injective k m⟩
  let F := joinConfigurationPath m k b.side
  let E (p : LabelledEndpoints A) (q : LabelledEndpoints C) : LabelledEndpoints B :=
    (joinConfiguration m k b.side (p.2, q.2), joinConfiguration m k b.side (p.1, q.1))
  let H (p : LabelledEndpoints B) := ENNReal.ofReal (symmetrizedHeatKernel B v rest p)
  let g (ω : ConfigurationPath B.particles B.side) := f (restrictConfigurationPath B J ω)
  let μ := freePathLaw m b.side s
  let ν := freePathLaw k b.side s
  let μB := freePathLaw B.particles B.side s
  let n := (B.particles.descFactorial k : ℝ≥0∞)
  let u := canonicalColdArmClock T s hs hShort
  let P (l : ℕ) := configurationPrefix l b.side u
  let w (ω : ConfigurationPath B.particles B.side) :=
    (interactionPathWeight A v s (restrictConfigurationPath B I ω) * H (ω 1, ω 0)) * g ω
  have hH : Measurable H := (measurable_symmetrizedHeatKernel B v rest).ennreal_ofReal
  have hR := (continuous_restrictConfigurationPath B J).measurable
  have hg : Measurable g := hf.comp hR
  have hW : Measurable w := ((((measurable_interactionPathWeight A v s).comp
    (continuous_restrictConfigurationPath B I).measurable).mul (hH.comp
      ((continuous_eval_const (1 : Time)).measurable.prodMk (continuous_eval_const (0 : Time)).measurable))).mul hg)
  have hPrefix (l : ℕ) := (configurationPrefix_continuous l b.side u).measurable
  have hPhysical : canonicalColdArmFactorialPathMeasure B v T s hs hShort k =
      n • (μB.withDensity (canonicalSubperiodArcDensity B v T s)).map (restrictConfigurationPath B J) := by
    unfold canonicalColdArmFactorialPathMeasure
    rw [canonicalHalfFactorialPathMeasure_eq_descFactorial_smul B v T J, Measure.map_smul _ (hPrefix k).aemeasurable,
      Measure.map_map (hPrefix k) hR]
    have hComm : P k ∘ restrictConfigurationPath B J = restrictConfigurationPath B J ∘ P B.particles := rfl
    rw [hComm, ← Measure.map_map hR (hPrefix B.particles)]
    rw [show u = canonicalColdArmClock T s hs hShort from rfl,
      map_canonicalHalfPathMeasure_subperiodPrefix_eq_withDensity]
  have hJoined : MeasurePreserving F (μ.prod ν) μB := joinConfigurationPath_preserving m k b.side s
  have hLeft (p : ConfigurationPath m b.side × ConfigurationPath k b.side) :
      restrictConfigurationPath B I (F p) = p.1 := by
    apply ContinuousMap.ext
    intro t
    funext i
    change Fin.addCases (p.1 t) (p.2 t) (Fin.castAdd k i) = p.1 t i
    exact Fin.addCases_left i
  have hRight (p : ConfigurationPath m b.side × ConfigurationPath k b.side) :
      restrictConfigurationPath B J (F p) = p.2 := by
    apply ContinuousMap.ext
    intro t
    funext i
    change Fin.addCases (p.1 t) (p.2 t) (Fin.natAdd m i) = p.2 t i
    exact Fin.addCases_right i
  have hSplitWeight (p : ConfigurationPath m b.side × ConfigurationPath k b.side) :
      w (F p) = (interactionPathWeight A v s p.1 * H (E (pathEndpoints A p.1) (pathEndpoints C p.2))) * f p.2 := by
    unfold w g
    rw [hLeft, hRight]
    rfl
  rw [hPhysical, lintegral_smul_measure, lintegral_map hf hR]
  change n * (∫⁻ ω, g ω ∂μB.withDensity (canonicalSubperiodArcDensity B v T s)) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_canonicalSubperiodArcDensity B v T s) hg]
  calc
    _ ≤ n * ∫⁻ ω, z * w ω ∂μB := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono
      intro ω
      have hDrop := interactionPathWeight_le_restrict B v hs.le I ω
      simpa only [Pi.mul_apply, canonicalSubperiodArcDensity, w, z, H, mul_assoc] using
        (mul_le_mul' (le_rfl (a := z)) (mul_le_mul' hDrop (le_rfl (a := H (ω 1, ω 0) * g ω))))
    _ = (n * z) * ∫⁻ p, w (F p) ∂μ.prod ν := by
      rw [lintegral_const_mul _ hW, hJoined.lintegral_comp hW, mul_assoc]
    _ = _ := by
      congr 1
      have hProd := lintegral_prod_symm' (μ := μ) (ν := ν) (fun p ↦ w (F p))
        (show Measurable (fun p ↦ w (F p)) from hW.comp hJoined.measurable)
      rw [hProd]
      apply lintegral_congr
      intro η
      let h (p : LabelledEndpoints A) := H (E p (pathEndpoints C η))
      have hJoin := (joinConfiguration_continuous m k b.side).measurable
      have hMeas : Measurable h := hH.comp
        ((hJoin.comp (measurable_snd.prodMk measurable_const)).prodMk
          (hJoin.comp (measurable_fst.prodMk measurable_const)))
      have hWeight : Measurable (fun ω : ConfigurationPath m b.side ↦ interactionPathWeight A v s ω * h (pathEndpoints A ω)) :=
        (measurable_interactionPathWeight A v s).mul (hMeas.comp (measurable_pathEndpoints A))
      simp only [hSplitWeight]
      rw [lintegral_mul_const _ hWeight]
      congr 1
      exact lintegral_freePath_weightedEndpoints A hs (measurable_interactionPathWeight A v s) hMeas

/-- After arc removal, any pointwise majorant of the actual weighted
singleton bridge majorizes the full selected endpoint test, with the
canonical normalization and arbitrary unused bath preserved. -/
theorem lintegral_canonicalSubperiodArmFactorialPathMeasure_segmentWeight_le_endpointMajorant
    (b : Box) (m k : ℕ) (v : Interaction) (T : Temperature) (s : ℝ)
    (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w)
    (U : LabelledEndpoints (b.withParticles 1) → ℝ≥0∞)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ U p) :
    let B := b.withParticles (m + k)
    let z := (ENNReal.ofReal (interactionPartitionFunction B v T))⁻¹
    (∫⁻ η, (∏ i, w (MarkedSegment.singleSegment η i)) ∂canonicalColdArmFactorialPathMeasure B v T s hs hShort k) ≤
      ((B.particles.descFactorial k : ℝ≥0∞) * z) * ∫⁻ p,
        canonicalSubperiodRemovedArcKernel b m k v s (T.val⁻¹ - s) p *
          (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i)) ∂EndpointVolume (b.withParticles k) := by
  intro B z
  let f := fun η : ConfigurationPath k b.side ↦ ∏ i, w (MarkedSegment.singleSegment η i)
  let K := canonicalSubperiodRemovedArcKernel b m k v s (T.val⁻¹ - s)
  have hK : Measurable K := measurable_canonicalSubperiodRemovedArcKernel b m k v s _
  have hf : Measurable f := measurable_segmentWeightProduct hw
  refine (lintegral_canonicalSubperiodArmFactorialPathMeasure_le_removedArcKernel b m k v T s hs hShort hf).trans ?_
  apply mul_le_mul' le_rfl
  calc
    _ = ∫⁻ p, bridgeEndpointKernel (b.withParticles k) s f p * K p ∂EndpointVolume (b.withParticles k) := by
      rw [← lintegral_freePath_weightedEndpoints (b.withParticles k) hs hf hK]
      exact lintegral_congr (fun η ↦ mul_comm _ _)
    _ ≤ _ := by
      apply lintegral_mono
      intro p
      change bridgeEndpointKernel (b.withParticles k) s f p * K p ≤
        K p * (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i))
      rw [mul_comm (K p)]
      apply mul_le_mul' _ le_rfl
      change bridgeEndpointKernel (⟨k, b.side⟩ : Box) s f p ≤ _
      have h := bridgeEndpointKernel_segmentWeightProduct b.side s k hw p
      change bridgeEndpointKernel (⟨k, b.side⟩ : Box) s f p = _ at h
      rw [h]
      exact Finset.prod_le_prod (fun i _ ↦ hU (coldSingletonEndpoint (b.withParticles k) p i))

/-- Unordered selections of physical short paths retain the factor `1/k!`
in the positive endpoint representation. -/
theorem lintegral_canonicalMarkedSubperiodUnorderedWeight_le_endpointMajorant
    (b : Box) (m k : ℕ) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w)
    (U : LabelledEndpoints (b.withParticles 1) → ℝ≥0∞)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ U p) :
    let B := b.withParticles (m + k)
    let z := (ENNReal.ofReal (interactionPartitionFunction B v T))⁻¹
    (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard k,
        ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)
      ∂canonicalMarkedLoopMeasure B v T α) ≤
      (k.factorial : ℝ≥0∞)⁻¹ * (((B.particles.descFactorial k : ℝ≥0∞) * z) * ∫⁻ p,
        canonicalSubperiodRemovedArcKernel b m k v s (T.val⁻¹ - s) p *
          (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i)) ∂EndpointVolume (b.withParticles k)) := by
  intro B z

  let u := canonicalColdArmClock T s hs hShort
  let P := configurationPrefix 1 b.side u
  let f := fun η : ConfigurationPath k b.side ↦ ∏ i, w (MarkedSegment.singleSegment η i)
  let W := w ∘ P
  have hP (l : ℕ) := (configurationPrefix_continuous l b.side u).measurable
  have hW : Measurable W := hw.comp (hP 1)
  have hM := measurable_canonicalMarkedFirstHalf B T
  have hSplit := MarkedSegment.lintegral_canonicalHalfFactorialPathMeasure_segmentWeightProduct B v T k hW
  have hUnordered (p : CanonicalLoopSample B × (Fin B.particles → Bool)) :
      (∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard k,
        ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)) =
      (k.factorial : ℝ≥0∞)⁻¹ * ∑ e : Fin k ↪ Fin B.particles,
        ∏ j, W (MarkedSegment.singleSegment (canonicalMarkedFirstHalf B T p) (e j)) :=
    MarkedSegment.sum_unorderedWeight_eq_factorial _ k
  have hFun : Measurable (fun ω : ConfigurationPath B.particles b.side ↦
      ∑ e : Fin k ↪ Fin B.particles, ∏ j, W (MarkedSegment.singleSegment ω (e j))) :=
    Finset.measurable_fun_sum _ fun e _ ↦ Finset.measurable_fun_prod _ fun j _ ↦
      hW.comp (continuous_restrictConfigurationPath B (fun _ : Fin 1 ↦ e j)).measurable
  have hf : Measurable f := measurable_segmentWeightProduct hw
  calc
    _ = (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ p, ∑ e : Fin k ↪ Fin B.particles,
        ∏ j, W (MarkedSegment.singleSegment (canonicalMarkedFirstHalf B T p) (e j))
        ∂canonicalMarkedLoopMeasure B v T α := by
      simp only [hUnordered]
      have hComp : Measurable (fun p ↦ ∑ e : Fin k ↪ Fin B.particles,
          ∏ j, W (MarkedSegment.singleSegment (canonicalMarkedFirstHalf B T p) (e j))) := hFun.comp hM
      exact lintegral_const_mul _ hComp
    _ = (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ e : Fin k ↪ Fin B.particles,
        ∏ j, W (MarkedSegment.singleSegment ω (e j)) ∂canonicalHalfPathMeasure B v T := by
      rw [← map_canonicalMarkedLoopMeasure_firstHalf B v T α]
      congr 1
      exact (lintegral_map hFun hM).symm
    _ = (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ ω, (∏ j, W (MarkedSegment.singleSegment ω j))
        ∂canonicalHalfFactorialPathMeasure B v T k := congrArg (fun r ↦ _ * r) hSplit.symm
    _ = (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ η, f η ∂canonicalColdArmFactorialPathMeasure B v T s hs hShort k := by
      unfold canonicalColdArmFactorialPathMeasure
      congr 1
      exact (lintegral_map hf (hP k)).symm
    _ ≤ _ := mul_le_mul' le_rfl
      (lintegral_canonicalSubperiodArmFactorialPathMeasure_segmentWeight_le_endpointMajorant b m k v T s hs hShort hw U hU)

end
end BoseEinstein
