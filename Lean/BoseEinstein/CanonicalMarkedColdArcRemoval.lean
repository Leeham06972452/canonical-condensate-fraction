import BoseEinstein.CanonicalMarkedColdArcLaw
import OAI.Analysis.HardSphere.Geometry.JoinConfiguration

/-! # Positive removal of interactions incident to observed short arcs -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Bath weights on the observed interval after removing all interactions
incident to the selected labels. The complementary bosonic kernel still
evolves the full particle sector. -/
def canonicalColdRemovedArcKernel (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    (t rest : ℝ) (p : LabelledEndpoints (b.withParticles k)) : ℝ≥0∞ :=
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let join := fun X Y ↦ joinConfiguration m k b.side (X, Y)
  ∫⁻ q, hardSphereBridgeKernel A a t q *
    ENNReal.ofReal (symmetrizedHeatKernel B (.hardSphere a) rest (join q.2 p.2, join q.1 p.1)) ∂EndpointVolume A

theorem measurable_canonicalColdRemovedArcKernel (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    (t rest : ℝ) : Measurable (canonicalColdRemovedArcKernel b m k a t rest) := by
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  have hJoin : Measurable (joinConfiguration m k b.side) :=
    (joinConfiguration_continuous m k b.side).measurable
  have hK : Measurable (hardSphereBridgeKernel A a t) :=
    measurable_bridgeEndpointKernel A t (measurable_interactionPathWeight A (.hardSphere a) t)
  have hS := (measurable_symmetrizedHeatKernel B (.hardSphere a) rest).ennreal_ofReal
  exact ((hK.comp measurable_snd).mul (hS.comp
    ((hJoin.comp (measurable_snd.snd.prodMk measurable_fst.snd)).prodMk
      (hJoin.comp (measurable_snd.fst.prodMk measurable_fst.fst))))).lintegral_prod_right'

set_option maxHeartbeats 1400000 in
/-- The normalized ordered factorial moment of physical short arcs is
bounded by the free observed paths tested against the explicit removed-arc
kernel with complementary duration `β-s`. -/
theorem lintegral_canonicalColdArmFactorialPathMeasure_le_removedArcKernel
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (s : ℝ)
    (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {f : ConfigurationPath k b.side → ℝ≥0∞} (hf : Measurable f) :
    let B := b.withParticles (m + k)
    let z := (ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹
    (∫⁻ η, f η ∂canonicalColdArmFactorialPathMeasure B (.hardSphere a) T s hs hShort k) ≤
      ((B.particles.descFactorial k : ℝ≥0∞) * z) * ∫⁻ η,
        canonicalColdRemovedArcKernel b m k a s (T.val⁻¹ - s) (pathEndpoints (b.withParticles k) η) * f η
          ∂freePathLaw k b.side s := by
  intro B z
  let A := b.withParticles m
  let C := b.withParticles k
  let v := Interaction.hardSphere a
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
      n • (μB.withDensity (canonicalColdArcDensity B a T s)).map (restrictConfigurationPath B J) := by
    unfold canonicalColdArmFactorialPathMeasure
    rw [canonicalHalfFactorialPathMeasure_eq_descFactorial_smul B v T J, Measure.map_smul _ (hPrefix k).aemeasurable,
      Measure.map_map (hPrefix k) hR]
    have hComm : P k ∘ restrictConfigurationPath B J = restrictConfigurationPath B J ∘ P B.particles := rfl
    rw [hComm, ← Measure.map_map hR (hPrefix B.particles)]
    rw [show u = canonicalColdArmClock T s hs hShort from rfl,
      map_canonicalHalfPathMeasure_coldPrefix_eq_withDensity]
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
  change n * (∫⁻ ω, g ω ∂μB.withDensity (canonicalColdArcDensity B a T s)) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_canonicalColdArcDensity B a T s) hg]
  calc
    _ ≤ n * ∫⁻ ω, z * w ω ∂μB := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono
      intro ω
      have hDrop := interactionPathWeight_le_restrict B v hs.le I ω
      simpa only [Pi.mul_apply, canonicalColdArcDensity, w, z, H, mul_assoc] using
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

end
end BoseEinstein
