import BoseEinstein.SparseFieldWeightedSector
import BoseEinstein.RootConfiguration
import BoseEinstein.SparseFieldWholePeriodRemoval
import BoseEinstein.HardSphereBufferComposition
import BoseEinstein.OpenArmWholePeriodElementaryLaw

/-!
# Time stationarity of the static-field position marginals

The diagonal one-body measure is obtained by integrating the tilted
endpoint kernels over the other cut and the other particles. Splitting
one weighted bridge at an interior time and recombining adjacent kernels
moves the cut while preserving the position law.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
open private hardSpherePathWeight_splitTime from BoseEinstein.HardSphereBufferComposition
open private interactionPathWeight_relabel from BoseEinstein.HalfPeriodExchangeability
open private interactionPathWeight_reverse_wholePeriod from BoseEinstein.OpenArmWholePeriodElementaryLaw
open private isFiniteMeasure_staticFieldReference from BoseEinstein.SparseFieldPressureMarginal
open private swapFixedLoopBranches from BoseEinstein.HalfPeriodBranchSwap

noncomputable section

/-- The joint density of the two configurations at the cuts in the tilted
canonical law. -/
def canonicalStaticFieldEndpointDensity (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s : ℝ) (e : LabelledEndpoints b) : ℝ≥0∞ :=
  let t := T.val⁻¹ / 2
  let a := s / T.val / 2
  let K := staticFieldEndpointKernel b v t f a
  (canonicalStaticFieldLoopMeasure b v T f s univ)⁻¹ *
    (ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin b.particles), K e * K (e.1, relabelConfiguration b σ e.2))

theorem measurable_canonicalStaticFieldEndpointDensity (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f) (s : ℝ) :
    Measurable (canonicalStaticFieldEndpointDensity b v T f s) := by
  let t := T.val⁻¹ / 2
  let a := s / T.val / 2
  have hK : Measurable (staticFieldEndpointKernel b v t f a) :=
    measurable_bridgeEndpointKernel b t ((measurable_interactionPathWeight b v t).mul
      (measurable_staticFieldHalfWeight b hf a))
  exact (Finset.measurable_sum _ fun σ _ ↦ hK.mul
    (hK.comp (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd))))
      |>.const_mul _ |>.const_mul _

/-- The normalized tilted loop law has exactly the product-kernel endpoint
density, summed over closing permutations. -/
theorem map_canonicalStaticFieldTiltedLaw_endpoints (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) (s : ℝ) :
    (canonicalStaticFieldTiltedLaw b v T f s).map (fun p ↦ p.2.1) =
      (EndpointVolume b).withDensity (canonicalStaticFieldEndpointDensity b v T f s) := by
  let t := T.val⁻¹ / 2
  let a := s / T.val / 2
  let K := staticFieldEndpointKernel b v t f a
  let Z := (canonicalStaticFieldLoopMeasure b v T f s univ)⁻¹
  let M := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  let P (σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b) :=
    K e * K (e.1, relabelConfiguration b σ e.2)
  have hK : Measurable K := measurable_bridgeEndpointKernel b t
    ((measurable_interactionPathWeight b v t).mul (measurable_staticFieldHalfWeight b hf a))
  have hP (σ : Equiv.Perm (Fin b.particles)) : Measurable (P σ) :=
    hK.mul (hK.comp (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd)))
  apply Measure.ext_of_lintegral
  intro g hg
  have hPG : Measurable (fun e ↦ (∑ σ, P σ e) * g e) :=
    (Finset.measurable_sum _ (fun σ _ ↦ hP σ)).mul hg
  rw [lintegral_map hg measurable_snd.fst, canonicalStaticFieldTiltedLaw_eq_normalize b v T hf hC hZ,
    lintegral_smul_measure, smul_eq_mul, lintegral_canonicalStaticFieldLoopMeasure_cut b v T hf s hg,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_canonicalStaticFieldEndpointDensity b v T hf s) hg]
  change _ = ∫⁻ e, (Z * (M * ∑ σ, P σ e)) * g e ∂EndpointVolume b
  simp_rw [mul_assoc]
  rw [lintegral_const_mul Z (hPG.const_mul M), lintegral_const_mul M hPG]
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum]
  · congr 2
    apply Finset.sum_congr rfl
    intro σ _
    apply lintegral_congr
    intro e
    ac_rfl
  · exact fun σ _ ↦ (hP σ).mul hg

/-- The configuration density at the common cut is the joint endpoint
density integrated over the closing cut. -/
def canonicalStaticFieldCutConfigurationDensity (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s : ℝ) (X : Configuration b) : ℝ≥0∞ :=
  ∫⁻ Y, canonicalStaticFieldEndpointDensity b v T f s (X, Y)

theorem measurable_canonicalStaticFieldCutConfigurationDensity (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f) (s : ℝ) :
    Measurable (canonicalStaticFieldCutConfigurationDensity b v T f s) :=
  (measurable_canonicalStaticFieldEndpointDensity b v T hf s).lintegral_prod_right'

theorem map_canonicalStaticFieldTiltedLaw_cut_configuration (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T) (s : ℝ) :
    (canonicalStaticFieldTiltedLaw b v T f s).map (fun p ↦ p.2.1.1) =
      (volume : Measure (Configuration b)).withDensity
        (canonicalStaticFieldCutConfigurationDensity b v T f s) := by
  change (canonicalStaticFieldTiltedLaw b v T f s).map
    (Prod.fst ∘ (fun p : CanonicalLoopSample b ↦ p.2.1)) = _
  rw [← Measure.map_map measurable_fst measurable_snd.fst,
    map_canonicalStaticFieldTiltedLaw_endpoints b v T hf hC hZ]
  exact map_fst_withDensity_prod (measurable_canonicalStaticFieldEndpointDensity b v T hf s)

/-- The diagonal one-body density at the cut sums the coordinate densities
over the particle labels. -/
def canonicalStaticFieldCutOneBodyDensity (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s : ℝ) (x : Torus b.side) : ℝ≥0∞ :=
  ∑ root : Fin b.particles, ∫⁻ U, canonicalStaticFieldCutConfigurationDensity b v T f s
    ((splitRootConfiguration b root).symm (x, U))

/-- The one-body endpoint measure in the tilted canonical law has the exact
spatial diagonal density. -/
theorem map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T) (s : ℝ) :
    (∑ root : Fin b.particles, (canonicalStaticFieldTiltedLaw b v T f s).map
      (fun p ↦ p.2.1.1 root)) =
        (volume : Measure (Torus b.side)).withDensity (canonicalStaticFieldCutOneBodyDensity b v T f s) := by
  let D := canonicalStaticFieldCutConfigurationDensity b v T f s
  have hD : Measurable D := measurable_canonicalStaticFieldCutConfigurationDensity b v T hf s
  let G (root : Fin b.particles) := D ∘ (splitRootConfiguration b root).symm
  let F (root : Fin b.particles) (x : Torus b.side) := ∫⁻ U, G root (x, U)
  have hG (root : Fin b.particles) : Measurable (G root) :=
    hD.comp (splitRootConfiguration b root).symm.measurable
  have hF (root : Fin b.particles) : Measurable (F root) := (hG root).lintegral_prod_right'
  have hRoot (root : Fin b.particles) :
      (canonicalStaticFieldTiltedLaw b v T f s).map (fun p ↦ p.2.1.1 root) =
        (volume : Measure (Torus b.side)).withDensity (F root) := by
    let E := splitRootConfiguration b root
    change (canonicalStaticFieldTiltedLaw b v T f s).map
      ((fun X : Configuration b ↦ X root) ∘ (fun p : CanonicalLoopSample b ↦ p.2.1.1)) = _
    rw [← Measure.map_map (measurable_pi_apply root) measurable_snd.fst.fst,
      map_canonicalStaticFieldTiltedLaw_cut_configuration b v T hf hC hZ]
    change ((volume : Measure (Configuration b)).withDensity D).map (Prod.fst ∘ E) = _
    rw [← Measure.map_map measurable_fst E.measurable,
      ← show G root ∘ E = D from funext (fun X ↦ congrArg D (E.symm_apply_apply X)),
      map_withDensity_comp_of_preserving (measurePreserving_splitRootConfiguration b root) (hG root)]
    exact map_fst_withDensity_prod (hG root)
  ext A hA
  simp only [hRoot, Measure.finsetSum_apply, withDensity_apply _ hA]
  exact (lintegral_finsetSum _ (fun root _ ↦ hF root)).symm

section WeightedKernel

/-- The path weight for the pair interaction and the signed external potential `w`. -/
def staticInteractionWeight (b : Box) (v : Interaction) (w : Torus b.side → ℝ)
    (t : ℝ) (ω : ConfigurationPath b.particles b.side) : ℝ≥0∞ :=
  interactionPathWeight b v t ω * wholePeriodFieldWeight b t w ω

private theorem measurable_staticInteractionWeight (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (t : ℝ) :
    Measurable (staticInteractionWeight b v w t) :=
  (measurable_interactionPathWeight b v t).mul (measurable_staticFieldHalfWeight b hw (-t))

private theorem staticInteractionWeight_splitTime (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (ω : ConfigurationPath b.particles b.side) :
    let u := splitTime l r hl hr
    staticInteractionWeight b v w (l + r) ω =
      staticInteractionWeight b v w l (configurationPrefix b.particles b.side u ω) *
        staticInteractionWeight b v w r (configurationSuffix b.particles b.side u ω) := by
  intro u
  have hW (v : Interaction) :
      interactionPathWeight b v (l + r) ω =
        interactionPathWeight b v l (configurationPrefix b.particles b.side u ω) *
          interactionPathWeight b v r (configurationSuffix b.particles b.side u ω) := by
    cases v with
    | bounded v =>
      simp only [interactionPathWeight, softPathWeight_split b v l r hl hr,
        ENNReal.ofReal_mul (softPathWeight_pos ..).le, u]
    | hardSphere a => exact congrFun (hardSpherePathWeight_splitTime b a hl hr) ω
  unfold staticInteractionWeight
  rw [hW, wholePeriodFieldWeight_splitTime b hl hr hw hC]
  ac_rfl

/-- The interacting kernel with a signed static field is symmetric in its
two pins. -/
theorem wholePeriodInteractingFieldKernel_symm (b : Box) (v : Interaction) (t : ℝ)
    {w : Torus b.side → ℝ} (hw : Measurable w) (p : LabelledEndpoints b) :
    wholePeriodInteractingFieldKernel b v t w p = wholePeriodInteractingFieldKernel b v t w p.swap := by
  have hR : staticInteractionWeight b v w t ∘ reverseConfigurationPath b.particles b.side =
      staticInteractionWeight b v w t := by
    funext ω
    change interactionPathWeight b v t (reverseConfigurationPath b.particles b.side ω) *
      wholePeriodFieldWeight b t w (reverseConfigurationPath b.particles b.side ω) =
        interactionPathWeight b v t ω * wholePeriodFieldWeight b t w ω
    rw [interactionPathWeight_reverse_wholePeriod]
    congr 1
    apply congrArg (fun A : ℝ ↦ ENNReal.ofReal (Real.exp (-t * A)))
    exact unitInterval.measurePreserving_symm.integral_comp unitInterval.symmMeasurableEquiv.measurableEmbedding
      (fun u ↦ ∑ i : Fin b.particles, w (ω u i))
  have h := bridgeEndpointKernel_comp_reverse b t p (measurable_staticInteractionWeight b v hw t)
  rw [hR] at h
  exact h

private theorem staticInteractionWeight_relabel (b : Box) (v : Interaction) (t : ℝ)
    (w : Torus b.side → ℝ) (σ : Equiv.Perm (Fin b.particles))
    (ω : ConfigurationPath b.particles b.side) :
    staticInteractionWeight b v w t (relabelPath b σ ω) = staticInteractionWeight b v w t ω := by
  unfold staticInteractionWeight
  rw [interactionPathWeight_relabel]
  congr 1
  apply congrArg (fun A : ℝ ↦ ENNReal.ofReal (Real.exp (-t * A)))
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
    simpa only [relabelPath_apply, relabelConfiguration_apply] using
      Equiv.sum_comp σ (fun i ↦ w (ω u i)))

/-- Relabeling the particles at both pins preserves the actual static-field
interacting kernel. -/
theorem wholePeriodInteractingFieldKernel_relabel (b : Box) (v : Interaction) (t : ℝ)
    (w : Torus b.side → ℝ) (σ : Equiv.Perm (Fin b.particles)) (X Y : Configuration b) :
    wholePeriodInteractingFieldKernel b v t w (relabelConfiguration b σ X, relabelConfiguration b σ Y) =
      wholePeriodInteractingFieldKernel b v t w (X, Y) := by
  let e : Direction b ≃ Direction b := σ.prodCongr (Equiv.refl (Fin 3))
  let R := relabelConfiguration b σ
  let B := MeasurableEquiv.piCongrLeft (fun _ : Direction b ↦ C(Time, ℝ)) e.symm
  let N := Equiv.piCongrLeft (fun _ : Direction b ↦ ℤ) e.symm
  let S := staticInteractionWeight b v w t
  have hB : MeasurePreserving B (coordinateBridge b.particles) (coordinateBridge b.particles) :=
    measurePreserving_piCongrLeft (fun _ : Direction b ↦ bridgeLaw) e.symm
  have hB_apply (β : CoordinatePaths b.particles) (j : Direction b) : B β j = β (e j) := by
    simp [B, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hN_apply (n : Direction b → ℤ) (j : Direction b) : N n j = n (e j) := by
    simp [N, Equiv.piCongrLeft_apply_eq_cast]
  let F (p : LabelledEndpoints b) (n : Direction b → ℤ) :=
    displacementPDF b t (windingDisplacement b p n) *
      bridgeWeightAverage b t S p.1 (windingDisplacement b p n)
  change (∑' n, F (R X, R Y) n) = ∑' n, F (X, Y) n
  rw [← N.tsum_eq (F (R X, R Y))]
  apply tsum_congr
  intro n
  let z := windingDisplacement b (X, Y) n
  let z' := windingDisplacement b (R X, R Y) (N n)
  have hZ (j : Direction b) : z' j = z (e j) := by
    rcases j with ⟨i, j⟩
    simp only [z', z, windingDisplacement, configurationFlat_apply, Pi.sub_apply,
      R, relabelConfiguration_apply, hN_apply]
    rfl
  have hPDF : displacementPDF b t z' = displacementPDF b t z := by
    unfold displacementPDF
    simp only [hZ]
    exact e.prod_comp (fun j ↦ gaussianPDF 0 (2 * t).toNNReal (z j))
  have hPath (β : CoordinatePaths b.particles) :
      bridgeTrajectory b t ((z', B β), R X) = relabelPath b σ (bridgeTrajectory b t ((z, β), X)) := by
    apply ContinuousMap.ext
    intro u
    funext i j
    simp only [bridgeTrajectory, ContinuousMap.coe_mk, displaceConfiguration, relabelPath_apply,
      R, relabelConfiguration_apply, hZ, hB_apply]
    rfl
  have hAvg : bridgeWeightAverage b t S (R X) z' = bridgeWeightAverage b t S X z := by
    unfold bridgeWeightAverage
    rw [← hB.lintegral_comp_emb B.measurableEmbedding
      (fun β ↦ S (bridgeTrajectory b t ((z', β), R X)))]
    apply lintegral_congr
    intro β
    rw [hPath]
    exact staticInteractionWeight_relabel b v t w σ _
  exact congrArg₂ (· * ·) hPDF hAvg

private theorem bridgeEndpointKernel_terminal_test (b : Box) {t : ℝ} (ht : 0 < t)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w)
    {g : Configuration b → ℝ≥0∞} (hg : Measurable g) (p : LabelledEndpoints b) :
    bridgeEndpointKernel b t (fun ω ↦ w ω * g (ω 1)) p = bridgeEndpointKernel b t w p * g p.2 := by
  let h (q : LabelledEndpoints b × ConfigurationPath b.particles b.side) := w q.2 * g (q.2 1)
  have hh : Measurable h := (hw.comp measurable_snd).mul
    (hg.comp (continuous_eval_const (1 : Time)).measurable |>.comp measurable_snd)
  rw [show (fun ω ↦ w ω * g (ω 1)) = (fun ω ↦ h (p, ω)) from rfl,
    bridgeEndpointKernel_eq_mul_pinnedPathWeightMean b ht hh p,
    show w = (fun ω ↦ (w ∘ Prod.snd) (p, ω)) from rfl,
    bridgeEndpointKernel_eq_mul_pinnedPathWeightMean b ht (hw.comp measurable_snd) p]
  unfold pinnedPathWeightMean h
  have hEnd := freePinnedPathLaw_endpoints_ae b t p
  rw [show (∫⁻ ω, w ω * g (ω 1) ∂freePinnedPathLaw b t p) =
      ∫⁻ ω, w ω * g p.2 ∂freePinnedPathLaw b t p from
    lintegral_congr_ae (hEnd.mono fun ω hω ↦ by
      have he : ω 1 = p.2 := congrArg Prod.snd hω
      change w ω * g (ω 1) = w ω * g p.2
      rw [he])]
  rw [lintegral_mul_const _ hw, mul_assoc]
  rfl

/-- Cutting a weighted bridge at an interior phase inserts a position test
at the joint in the composition of its two weighted endpoint kernels. -/
theorem wholePeriodInteractingFieldKernel_cut_ae (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) {g : Configuration b → ℝ≥0∞} (hg : Measurable g) :
    let u := splitTime l r hl hr
    bridgeEndpointKernel b (l + r) (fun ω ↦ staticInteractionWeight b v w (l + r) ω * g (ω u)) =ᵐ[
      EndpointVolume b] fun p ↦ ∫⁻ Y, g Y * wholePeriodInteractingFieldKernel b v l w (p.1, Y) *
        wholePeriodInteractingFieldKernel b v r w (Y, p.2) := by
  intro u
  let W := staticInteractionWeight b v w
  have hW (t : ℝ) : Measurable (W t) := measurable_staticInteractionWeight b v hw t
  let G (ω : ConfigurationPath b.particles b.side) := W l ω * g (ω 1)
  have hG : Measurable G := (hW l).mul (hg.comp (continuous_eval_const (1 : Time)).measurable)
  let U := configurationPrefix b.particles b.side u
  let V := configurationSuffix b.particles b.side u
  have hEq (ω : ConfigurationPath b.particles b.side) :
      W (l + r) ω * g (ω u) = G (U ω) * W r (V ω) := by
    have hEnd : U ω 1 = ω u := by simp only [U, configurationPrefix, ContinuousMap.comp_apply, prefixTime_one]
    have hSplit : W (l + r) ω = W l (U ω) * W r (V ω) :=
      staticInteractionWeight_splitTime b v hl hr hw hC ω
    rw [hSplit]
    change _ = (W l (U ω) * g (U ω 1)) * W r (V ω)
    rw [hEnd]
    ac_rfl
  rw [funext hEq]
  filter_upwards [bridgeEndpointKernel_splitTime_ae b hl hr hG (hW r)] with p hp
  rw [hp]
  apply lintegral_congr
  intro Y
  rw [bridgeEndpointKernel_terminal_test b hl (hW l) hg, mul_comm (g Y)]
  rfl

/-- Static-field interacting kernels compose at positive neighboring times. -/
theorem wholePeriodInteractingFieldKernel_add_ae (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    wholePeriodInteractingFieldKernel b v (l + r) w =ᵐ[EndpointVolume b] fun p ↦
      ∫⁻ Y, wholePeriodInteractingFieldKernel b v l w (p.1, Y) *
        wholePeriodInteractingFieldKernel b v r w (Y, p.2) := by
  change bridgeEndpointKernel b (l + r) (staticInteractionWeight b v w (l + r)) =ᵐ[_] _
  simpa only [mul_one, one_mul] using wholePeriodInteractingFieldKernel_cut_ae
    b v hl hr hw hC (g := fun _ ↦ 1) measurable_const

end WeightedKernel

section Recut

private theorem measurable_wholePeriodInteractingFieldKernel (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (t : ℝ) :
    Measurable (wholePeriodInteractingFieldKernel b v t w) :=
  measurable_bridgeEndpointKernel b t (measurable_staticInteractionWeight b v hw t)

private theorem wholePeriodInteractingFieldKernel_swap_relabel (b : Box) (v : Interaction) (t : ℝ)
    {w : Torus b.side → ℝ} (hw : Measurable w) (σ : Equiv.Perm (Fin b.particles))
    (X Y : Configuration b) :
    wholePeriodInteractingFieldKernel b v t w (X, relabelConfiguration b σ Y) =
      wholePeriodInteractingFieldKernel b v t w (Y, relabelConfiguration b σ.symm X) := by
  let K := wholePeriodInteractingFieldKernel b v t w
  let R := relabelConfiguration b σ
  let S := relabelConfiguration b σ.symm
  have hS : R (S X) = X := by
    funext i
    simp [R, S, relabelConfiguration_apply]
  calc
    _ = K (R Y, X) := wholePeriodInteractingFieldKernel_symm b v t hw (X, R Y)
    _ = K (Y, S X) := by
      have h := wholePeriodInteractingFieldKernel_relabel b v t w σ Y (S X)
      change K (R Y, R (S X)) = _ at h
      rwa [hS] at h

private def recutFieldIntegral (b : Box) (v : Interaction) (w : Torus b.side → ℝ)
    (l r t : ℝ) (σ : Equiv.Perm (Fin b.particles)) (g : Configuration b → ℝ≥0∞) : ℝ≥0∞ :=
  let K (t : ℝ) := wholePeriodInteractingFieldKernel b v t w
  ∫⁻ p, (∫⁻ Y, g Y * K l (p.1, Y) * K r (Y, p.2)) * K t (p.1, relabelConfiguration b σ p.2)
    ∂EndpointVolume b

set_option maxHeartbeats 850000 in
private theorem recutFieldIntegral_collapse (b : Box) (v : Interaction) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {l r t : ℝ} (hl : 0 < l) (ht : 0 < t)
    (σ : Equiv.Perm (Fin b.particles)) {g : Configuration b → ℝ≥0∞} (hg : Measurable g) :
    let K := fun s ↦ wholePeriodInteractingFieldKernel b v s w
    recutFieldIntegral b v w l r t σ g =
      ∫⁻ p, g p.1 * K r p * K (l + t) (p.1, relabelConfiguration b σ p.2) ∂EndpointVolume b := by
  intro K
  let X := Configuration b
  let μ : Measure X := volume
  let R := relabelConfiguration b σ
  let H (p : LabelledEndpoints b) (Y : X) := g Y * K l (p.1, Y) * K r (Y, p.2) * K t (p.1, R p.2)
  have hK (s : ℝ) : Measurable (K s) := measurable_wholePeriodInteractingFieldKernel b v hw s
  have hH : Measurable (Function.uncurry H) :=
    (((hg.comp measurable_snd).mul ((hK l).comp (measurable_fst.fst.prodMk measurable_snd))).mul
      ((hK r).comp (measurable_snd.prodMk measurable_fst.snd))).mul
        ((hK t).comp (measurable_fst.fst.prodMk (R.measurable.comp measurable_fst.snd)))
  let V (p : LabelledEndpoints b) := g p.1 * K r p *
    (∫⁻ x, K l (p.1, x) * K t (x, R p.2) ∂μ)
  have hV : Measurable V := ((hg.comp measurable_fst).mul (hK r)).mul
    (((hK l).comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((hK t).comp (measurable_snd.prodMk (R.measurable.comp measurable_fst.snd)))).lintegral_prod_right'
  calc
    _ = ∫⁻ p, ∫⁻ Y, H p Y ∂μ ∂EndpointVolume b := by
      apply lintegral_congr
      intro p
      have hP : Measurable (fun Y : X ↦ g Y * K l (p.1, Y) * K r (Y, p.2)) :=
        (hg.mul ((hK l).comp (measurable_const.prodMk measurable_id))).mul
          ((hK r).comp (measurable_id.prodMk measurable_const))
      exact (lintegral_mul_const _ hP).symm
    _ = ∫⁻ Y, ∫⁻ p, H p Y ∂EndpointVolume b ∂μ := lintegral_lintegral_swap hH.aemeasurable
    _ = ∫⁻ Y, ∫⁻ z, V (Y, z) ∂μ ∂μ := by
      apply lintegral_congr
      intro Y
      have hHY : Measurable (fun p : LabelledEndpoints b ↦ H p Y) :=
        hH.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_prod_symm' _ hHY]
      apply lintegral_congr
      intro z
      have hx : Measurable (fun x : X ↦ K l (Y, x) * K t (x, R z)) :=
        ((hK l).comp (measurable_const.prodMk measurable_id)).mul
          ((hK t).comp (measurable_id.prodMk measurable_const))
      change (∫⁻ x, H (x, z) Y ∂μ) = _
      unfold V
      rw [← lintegral_const_mul _ hx]
      apply lintegral_congr
      intro x
      have hs : K l (x, Y) = K l (Y, x) :=
        wholePeriodInteractingFieldKernel_symm b v l hw (x, Y)
      unfold H
      rw [hs]
      ac_rfl
    _ = ∫⁻ p, V p ∂EndpointVolume b := (lintegral_prod _ hV.aemeasurable).symm
    _ = _ := by
      have hR := (MeasurePreserving.id μ).prod (measurePreserving_relabelConfiguration b σ)
      have hComp := hR.quasiMeasurePreserving.ae
        (wholePeriodInteractingFieldKernel_add_ae b v hl ht hw hC)
      apply lintegral_congr_ae
      filter_upwards [hComp] with p hp
      change K (l + t) (p.1, R p.2) = ∫⁻ x, K l (p.1, x) * K t (x, R p.2) ∂μ at hp
      unfold V
      rw [← hp]

private theorem recutFieldIntegral_flip (b : Box) (v : Interaction) {w : Torus b.side → ℝ}
    (hw : Measurable w) (l r t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (g : Configuration b → ℝ≥0∞) :
    recutFieldIntegral b v w l r t σ g = recutFieldIntegral b v w r l t σ.symm g := by
  let X := Configuration b
  let μ : Measure X := volume
  let K (s : ℝ) := wholePeriodInteractingFieldKernel b v s w
  let R := relabelConfiguration b σ
  let S := relabelConfiguration b σ.symm
  let F (p : LabelledEndpoints b) := (∫⁻ Y, g Y * K r (p.1, Y) * K l (Y, p.2) ∂μ) * K t (p.1, S p.2)
  calc
    _ = ∫⁻ p, F p.swap ∂EndpointVolume b := by
      apply lintegral_congr
      intro p
      change (∫⁻ Y, g Y * K l (p.1, Y) * K r (Y, p.2) ∂μ) * K t (p.1, R p.2) = F p.swap
      have hOne : K t (p.1, R p.2) = K t (p.2, S p.1) :=
        wholePeriodInteractingFieldKernel_swap_relabel b v t hw σ p.1 p.2
      unfold F
      rw [hOne]
      congr 1
      apply lintegral_congr
      intro Y
      rw [show K l (p.1, Y) = K l (Y, p.1) from wholePeriodInteractingFieldKernel_symm b v l hw (p.1, Y),
        show K r (Y, p.2) = K r (p.2, Y) from wholePeriodInteractingFieldKernel_symm b v r hw (Y, p.2)]
      exact mul_right_comm _ _ _
    _ = _ := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).lintegral_comp_emb
      (MeasurableEquiv.prodComm : X × X ≃ᵐ X × X).measurableEmbedding F

private theorem recutFieldIntegral_eq_half (b : Box) (v : Interaction) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {l r t : ℝ} (hl : 0 < l) (hr : 0 < r) (hTime : l + r = t)
    (σ : Equiv.Perm (Fin b.particles)) {g : Configuration b → ℝ≥0∞} (hg : Measurable g) :
    let K := wholePeriodInteractingFieldKernel b v t w
    recutFieldIntegral b v w l r t σ g =
      ∫⁻ p, g p.1 * K p * K (p.1, relabelConfiguration b σ.symm p.2) ∂EndpointVolume b := by
  intro K
  have ht := hTime ▸ add_pos hl hr
  rw [recutFieldIntegral_collapse b v hw hC hl ht σ hg, add_comm l t,
    ← recutFieldIntegral_collapse b v hw hC ht hl σ hg,
    recutFieldIntegral_flip b v hw t r l σ g, recutFieldIntegral_collapse b v hw hC hr hl σ.symm hg,
    add_comm r l, hTime]

end Recut

section PhaseMarginal

private theorem bridgeEndpointKernel_weighted_interaction (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) {G : ConfigurationPath b.particles b.side → ℝ≥0∞} (hG : Measurable G)
    (e : LabelledEndpoints b) :
    bridgeEndpointKernel b t (fun ω ↦ interactionPathWeight b v t ω * G ω) e =
      bridgeEndpointKernel b t (fun _ ↦ 1) e * ∫⁻ ω, G ω ∂interactionPinnedBranchMeasure b v t e := by
  rw [interactionPinnedBranchMeasure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_interactionPathWeight b v t) hG]
  exact bridgeEndpointKernel_eq_mul_pinnedPathWeightMean b ht
    (((measurable_interactionPathWeight b v t).mul hG).comp measurable_snd) e

set_option maxHeartbeats 1100000 in
private theorem lintegral_staticFieldLoopMeasure_firstHalfPhase (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) (u : Time)
    {g : Configuration b → ℝ≥0∞} (hg : Measurable g) :
    let t := T.val⁻¹ / 2
    (∫⁻ p, g (canonicalLoopHalfPath b T false p u) ∂canonicalStaticFieldLoopMeasure b v T w (-1)) =
      ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ e,
          bridgeEndpointKernel b t (fun ω ↦ staticInteractionWeight b v w t ω * g (ω u)) e *
            wholePeriodInteractingFieldKernel b v t w (e.1, relabelConfiguration b σ e.2)
          ∂EndpointVolume b := by
  intro t
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  let W := wholePeriodFieldWeight b t w
  let G (ω : ConfigurationPath b.particles b.side) := W ω * g (ω u)
  let F (q : LabelledEndpoints b × (ConfigurationPath b.particles b.side ×
      ConfigurationPath b.particles b.side)) := G q.2.1 * W q.2.2
  have hW : Measurable W := measurable_staticFieldHalfWeight b hw (-t)
  have hG : Measurable G := hW.mul (hg.comp (continuous_eval_const u).measurable)
  have hF : Measurable F := (hG.comp measurable_snd.fst).mul (hW.comp measurable_snd.snd)
  have hField := ((measurable_canonicalStaticFieldOccupation b T hw).const_mul
    ((-1 : ℝ) / T.val)).exp.ennreal_ofReal
  have hTest : Measurable (fun p : CanonicalLoopSample b ↦ g (canonicalLoopHalfPath b T false p u)) :=
    hg.comp ((continuous_eval_const u).measurable.comp (measurable_canonicalLoopHalfPath b T false))
  rw [canonicalStaticFieldLoopMeasure, lintegral_withDensity_eq_lintegral_mul _ hField hTest]
  have hWeight (p : CanonicalLoopSample b) :
      ENNReal.ofReal (Real.exp (((-1 : ℝ) / T.val) * canonicalStaticFieldOccupation b T w p)) *
        g (canonicalLoopHalfPath b T false p u) = F (canonicalLoopCutPaths b T p) := by
    unfold F G canonicalLoopCutPaths W wholePeriodFieldWeight staticFieldHalfWeight
      canonicalStaticFieldOccupation
    rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    simp only [t, div_eq_mul_inv]
    ring
  change (∫⁻ p : CanonicalLoopSample b,
    ENNReal.ofReal (Real.exp (((-1 : ℝ) / T.val) * canonicalStaticFieldOccupation b T w p)) *
      g (canonicalLoopHalfPath b T false p u) ∂permutationLoopMeasure b v t) = _
  simp_rw [hWeight]
  rw [permutationLoopMeasure, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have hObs : Measurable (fun p ↦ F (canonicalLoopCutPaths b T p)) :=
    hF.comp (measurable_canonicalLoopCutPaths b T)
  have hσ : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  rw [lintegral_map hObs hσ]
  change (∫⁻ p, F (p.1, singletonBathBranches b t (σ, p)) ∂fixedPermutationLoopMeasure b v t σ) = _
  rw [lintegral_fixedPermutationLoopMeasure_pinnedBranches b v ht σ hF]
  apply lintegral_congr
  intro e
  let e' := (e.1, relabelConfiguration b σ e.2)
  let μ := interactionPinnedBranchMeasure b v t e
  let ν := interactionPinnedBranchMeasure b v t e'
  let _ : IsFiniteMeasure ν := isFiniteMeasure_staticFieldReference b v ht e'
  let K₀ := bridgeEndpointKernel b t (fun _ ↦ 1)
  let H (ω : ConfigurationPath b.particles b.side) := interactionPathWeight b v t ω * G ω
  have hH : (fun ω ↦ staticInteractionWeight b v w t ω * g (ω u)) = H := by
    funext ω
    exact mul_assoc _ _ _
  rw [hH, bridgeEndpointKernel_weighted_interaction b v ht hG]
  change K₀ e * K₀ e' *
      (∫⁻ q : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side,
        G q.1 * W q.2 ∂μ.prod ν) =
      (K₀ e * ∫⁻ ω, G ω ∂μ) *
        bridgeEndpointKernel b t (fun ω ↦ interactionPathWeight b v t ω * W ω) e'
  rw [bridgeEndpointKernel_weighted_interaction b v ht hW,
    lintegral_prod_mul hG.aemeasurable hW.aemeasurable]
  ac_rfl

private theorem lintegral_staticFieldLoopMeasure_firstHalfPhase_eq_cut (b : Box) (v : Interaction)
    (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (u : Time) (hu : 0 < (u : ℝ)) (hu' : (u : ℝ) < 1)
    {g : Configuration b → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g (canonicalLoopHalfPath b T false p u) ∂canonicalStaticFieldLoopMeasure b v T w (-1)) =
      ∫⁻ p, g p.2.1.1 ∂canonicalStaticFieldLoopMeasure b v T w (-1) := by
  let t := T.val⁻¹ / 2
  let l := t * (u : ℝ)
  let r := t - l
  let K (s : ℝ) := wholePeriodInteractingFieldKernel b v s w
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hl : 0 < l := mul_pos ht hu
  have hr : 0 < r := sub_pos.mpr ((mul_lt_mul_of_pos_left hu' ht).trans_eq (mul_one _))
  have hTime : l + r = t := add_sub_cancel l t
  have huSplit : splitTime l r hl hr = u := by
    apply Subtype.ext
    change l / (l + r) = (u : ℝ)
    rw [hTime]
    exact (div_eq_iff ht.ne').mpr (mul_comm _ _)
  have hAtPhase := wholePeriodInteractingFieldKernel_cut_ae b v hl hr hw hC hg
  change bridgeEndpointKernel b (l + r)
    (fun ω ↦ staticInteractionWeight b v w (l + r) ω * g (ω (splitTime l r hl hr))) =ᵐ[_]
      fun p ↦ ∫⁻ Y, g Y * K l (p.1, Y) * K r (Y, p.2) at hAtPhase
  rw [huSplit, hTime] at hAtPhase
  let M := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  let J (σ : Equiv.Perm (Fin b.particles)) :=
    ∫⁻ p, g p.1 * K t p * K t (p.1, relabelConfiguration b σ p.2) ∂EndpointVolume b
  let E : Equiv.Perm (Equiv.Perm (Fin b.particles)) := ⟨Equiv.symm, Equiv.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  calc
    _ = M * ∑ σ : Equiv.Perm (Fin b.particles), recutFieldIntegral b v w l r t σ g := by
      rw [lintegral_staticFieldLoopMeasure_firstHalfPhase b v T hw u hg]
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      apply lintegral_congr_ae
      filter_upwards [hAtPhase] with p hp
      rw [hp]
    _ = M * ∑ σ : Equiv.Perm (Fin b.particles), J (E σ) := by
      congr 1
      exact Finset.sum_congr rfl fun σ _ ↦ recutFieldIntegral_eq_half b v hw hC hl hr hTime σ hg
    _ = M * ∑ σ : Equiv.Perm (Fin b.particles), J σ := congrArg (M * ·) (Equiv.sum_comp E J)
    _ = _ := by
      have h := lintegral_canonicalStaticFieldLoopMeasure_cut b v T hw (-1) (hg.comp measurable_fst)
      have ha : (-1 : ℝ) / T.val / 2 = -t := by simp only [t, div_eq_mul_inv, neg_mul, one_mul]
      rw [ha] at h
      exact h.symm

private theorem lintegral_staticFieldLoopMeasure_closingCut_eq_commonCut (b : Box) (v : Interaction)
    (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    {g : Configuration b → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g p.2.1.2 ∂canonicalStaticFieldLoopMeasure b v T w (-1)) =
      ∫⁻ p, g p.2.1.1 ∂canonicalStaticFieldLoopMeasure b v T w (-1) := by
  let t := T.val⁻¹ / 2
  let K := wholePeriodInteractingFieldKernel b v t w
  let M := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  let E : Equiv.Perm (Equiv.Perm (Fin b.particles)) := ⟨Equiv.symm, Equiv.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let G (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b) :=
    g p.1 * K p * K (p.1, relabelConfiguration b σ p.2)
  have ha : (-1 : ℝ) / T.val / 2 = -t := by simp only [t, div_eq_mul_inv, neg_mul, one_mul]
  have hRight := lintegral_canonicalStaticFieldLoopMeasure_cut b v T hw (-1) (hg.comp measurable_snd)
  have hLeft := lintegral_canonicalStaticFieldLoopMeasure_cut b v T hw (-1) (hg.comp measurable_fst)
  rw [ha] at hRight hLeft
  refine hRight.trans (_root_.Eq.trans ?_ hLeft.symm)
  calc
    _ = M * ∑ σ : Equiv.Perm (Fin b.particles), (∫⁻ p, G (E σ) p ∂EndpointVolume b) := by
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      calc
        _ = ∫⁻ p, G (E σ) p.swap ∂EndpointVolume b := by
          apply lintegral_congr
          intro p
          change g p.2 * K p * K (p.1, relabelConfiguration b σ p.2) = _
          have hK : K p = K p.swap := wholePeriodInteractingFieldKernel_symm b v t hw p
          have hR := wholePeriodInteractingFieldKernel_swap_relabel b v t hw σ p.1 p.2
          change K (p.1, relabelConfiguration b σ p.2) = _ at hR
          rw [hK, hR]
          rfl
        _ = _ := Measure.measurePreserving_swap.lintegral_comp_emb
          (MeasurableEquiv.prodComm : LabelledEndpoints b ≃ᵐ LabelledEndpoints b).measurableEmbedding _
    _ = _ := congrArg (M * ·) (Equiv.sum_comp E (fun σ ↦ ∫⁻ p, G σ p ∂EndpointVolume b))

set_option maxHeartbeats 850000 in
private theorem measurePreserving_swapCanonicalLoopBranches_tilted (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f) (s : ℝ) :
    MeasurePreserving (swapCanonicalLoopBranches b) (canonicalStaticFieldTiltedLaw b v T f s)
      (canonicalStaticFieldTiltedLaw b v T f s) := by
  let S := swapCanonicalLoopBranches b
  let μ := canonicalLoopMeasure b v T
  let A := canonicalStaticFieldOccupation b T f
  let Z := staticFieldPartitionRatio μ A (s / T.val)
  let W (p : CanonicalLoopSample b) := ENNReal.ofReal (Real.exp ((s / T.val) * A p) / Z)
  have hS := measurePreserving_swapCanonicalLoopBranches b v T
  have hTwice (p : CanonicalLoopSample b) : S (S p) = p := by
    rcases p with ⟨σ, ⟨X, Y⟩, P, Q⟩
    have hY : relabelConfiguration b σ⁻¹ (relabelConfiguration b σ Y) = Y := by
      funext i
      simp [relabelConfiguration_apply]
    simp only [S, swapCanonicalLoopBranches, swapFixedLoopBranches, inv_inv, hY]
  have hA (p : CanonicalLoopSample b) : A (S p) = A p := by
    have hFalse (q : CanonicalLoopSample b) :
        canonicalLoopHalfPath b T false (S q) = canonicalLoopHalfPath b T true q := rfl
    have hTrue : canonicalLoopHalfPath b T true (S p) = canonicalLoopHalfPath b T false p := by
      rw [← hFalse, hTwice]
    unfold A canonicalStaticFieldOccupation
    rw [hFalse, hTrue, add_comm]
  have hW : Measurable W :=
    (((measurable_canonicalStaticFieldOccupation b T hf).const_mul _).exp.div_const _).ennreal_ofReal
  refine ⟨hS.measurable, ?_⟩
  change (μ.withDensity W).map S = μ.withDensity W
  have hEq : W ∘ S = W := funext fun p ↦ by simp only [W, Function.comp_apply, hA]
  have hMap := map_withDensity_comp_of_preserving hS hW
  change (μ.withDensity (W ∘ S)).map S = μ.withDensity W at hMap
  rwa [hEq] at hMap

private theorem canonicalStaticFieldLoopMeasure_scale (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s : ℝ) :
    canonicalStaticFieldLoopMeasure b v T (fun x ↦ -s * f x) (-1) =
      canonicalStaticFieldLoopMeasure b v T f s := by
  unfold canonicalStaticFieldLoopMeasure
  congr 1
  funext p
  simp only [canonicalStaticFieldOccupation, staticFieldHalfOccupation, ← Finset.mul_sum, integral_const_mul]
  congr 2
  ring

private theorem lintegral_canonicalStaticFieldTiltedLaw_firstHalf_eq_cut (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) (s : ℝ) (u : Time)
    {g : Configuration b → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g (canonicalLoopHalfPath b T false p u) ∂canonicalStaticFieldTiltedLaw b v T f s) =
      ∫⁻ p, g p.2.1.1 ∂canonicalStaticFieldTiltedLaw b v T f s := by
  let ν := canonicalStaticFieldTiltedLaw b v T f s
  let w (x : Torus b.side) := -s * f x
  have hw : Measurable w := hf.const_mul _
  have hwC (x : Torus b.side) : |w x| ≤ |-s| * C := by
    rw [show w x = -s * f x from rfl, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
  have hEnd : ∀ᵐ p ∂ν, pathEndpoints b (canonicalLoopHalfPath b T false p) =
      (p.2.1.1, p.2.1.2) := by
    have h := canonicalLoopHalfPath_endpoints_ae b v T false
    simp only [Bool.false_eq_true, ite_false] at h
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  obtain hu₀ | hu := u.property.1.eq_or_lt
  · have hZero : u = 0 := Subtype.ext hu₀.symm
    subst u
    apply lintegral_congr_ae
    exact hEnd.mono fun p hp ↦ congrArg g (congrArg Prod.fst hp)
  obtain hu₁ | hu' := u.property.2.eq_or_lt
  · have hOne : u = 1 := Subtype.ext hu₁
    subst u
    calc
      _ = ∫⁻ p, g p.2.1.2 ∂ν :=
        lintegral_congr_ae (hEnd.mono fun p hp ↦ congrArg g (congrArg Prod.snd hp))
      _ = _ := by
        unfold ν
        rw [canonicalStaticFieldTiltedLaw_eq_normalize b v T hf hC hZ,
          ← canonicalStaticFieldLoopMeasure_scale b v T f s]
        simp only [lintegral_smul_measure, smul_eq_mul]
        exact congrArg (_ * ·) (lintegral_staticFieldLoopMeasure_closingCut_eq_commonCut b v T hw hg)
  rw [canonicalStaticFieldTiltedLaw_eq_normalize b v T hf hC hZ,
    ← canonicalStaticFieldLoopMeasure_scale b v T f s]
  simp only [lintegral_smul_measure, smul_eq_mul]
  exact congrArg (_ * ·) (lintegral_staticFieldLoopMeasure_firstHalfPhase_eq_cut b v T hw hwC u hu hu' hg)

/-- The tilted static-field configuration marginal is independent of the
physical time, including both recorded cuts. -/
theorem map_canonicalStaticFieldTiltedLaw_phase_eq_cut (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T)
    (s : ℝ) (side : Bool) (u : Time) :
    (canonicalStaticFieldTiltedLaw b v T f s).map (fun p ↦ canonicalLoopHalfPath b T side p u) =
      (canonicalStaticFieldTiltedLaw b v T f s).map (fun p ↦ p.2.1.1) := by
  let Q (c : Bool) (p : CanonicalLoopSample b) := canonicalLoopHalfPath b T c p u
  have hQ (c : Bool) : Measurable (Q c) :=
    (continuous_eval_const u).measurable.comp (measurable_canonicalLoopHalfPath b T c)
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (hQ side), lintegral_map hg measurable_snd.fst.fst]
  cases side
  · exact lintegral_canonicalStaticFieldTiltedLaw_firstHalf_eq_cut b v T hf hC hZ s u hg
  · calc
      _ = ∫⁻ p, g (Q false p) ∂canonicalStaticFieldTiltedLaw b v T f s :=
        (measurePreserving_swapCanonicalLoopBranches_tilted b v T hf s).lintegral_comp (hg.comp (hQ false))
      _ = _ := lintegral_canonicalStaticFieldTiltedLaw_firstHalf_eq_cut b v T hf hC hZ s u hg

/-- Temporal stationarity identifies the tilted period-average exactly with
the diagonal one-body expectation at the common cut. -/
theorem canonicalStaticFieldTiltedOccupation_eq_cut (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T)
    (s : ℝ) :
    canonicalStaticFieldTiltedOccupation b v T f s = canonicalStaticFieldCutOccupation b v T f s := by
  apply canonicalStaticFieldTiltedOccupation_eq_cut_of_phaseMean b v T hf hC hZ s
  intro side u
  let G (X : Configuration b) := ∑ i : Fin b.particles, f (X i)
  have hG : Measurable G := Finset.measurable_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i)
  have hQ : Measurable (fun p : CanonicalLoopSample b ↦ canonicalLoopHalfPath b T side p u) :=
    (continuous_eval_const u).measurable.comp (measurable_canonicalLoopHalfPath b T side)
  let hPhase := map_canonicalStaticFieldTiltedLaw_phase_eq_cut b v T hf hC hZ s side u
  change (∫ p, G (canonicalLoopHalfPath b T side p u) ∂canonicalStaticFieldTiltedLaw b v T f s) =
    ∫ p, G p.2.1.1 ∂canonicalStaticFieldTiltedLaw b v T f s
  rw [← integral_map_of_stronglyMeasurable hQ hG.stronglyMeasurable,
    hPhase, integral_map_of_stronglyMeasurable measurable_snd.fst.fst hG.stronglyMeasurable]

/-- The field occupation is the spatial integral against the diagonal
one-body density in the tilted law. -/
theorem canonicalStaticFieldTiltedOccupation_eq_density (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T)
    (s : ℝ) :
    canonicalStaticFieldTiltedOccupation b v T f s =
      ∫ x, f x * (canonicalStaticFieldCutOneBodyDensity b v T f s x).toReal := by
  let μ := canonicalLoopMeasure b v T
  let ν := canonicalStaticFieldTiltedLaw b v T f s
  let D := canonicalStaticFieldCutOneBodyDensity b v T f s
  let X (i : Fin b.particles) (p : CanonicalLoopSample b) := p.2.1.1 i
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_staticFieldTiltedLaw μ (measurable_canonicalStaticFieldOccupation b T hf)
      (abs_canonicalStaticFieldOccupation_le b T hC) (s / T.val)
  have hX (i : Fin b.particles) : Measurable (X i) :=
    (measurable_pi_apply i).comp measurable_snd.fst.fst
  have hInt (i : Fin b.particles) : Integrable f (ν.map (X i)) := by
    let _ := ν.isFiniteMeasure_map (X i)
    exact Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)
  have hObsInt (i : Fin b.particles) : Integrable (fun p ↦ f (X i p)) ν :=
    (integrable_map_measure hf.aestronglyMeasurable (hX i).aemeasurable).mp (hInt i)
  have hLaw : (∑ i, ν.map (X i)) = volume.withDensity D :=
    map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hf hC hZ s
  have hD : Measurable D := Finset.measurable_sum _ fun i _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity b v T hf s).comp
      (splitRootConfiguration b i).symm.measurable).lintegral_prod_right'
  have hMass : (∫⁻ x, D x) = b.particles := by
    rw [← show (volume.withDensity D) univ = ∫⁻ x, D x by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ],
      ← hLaw, Measure.finsetSum_apply]
    have hOne (i : Fin b.particles) : (ν.map (X i)) univ = 1 := by
      rw [Measure.map_apply (hX i) MeasurableSet.univ, preimage_univ, measure_univ]
    simp only [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  have hFin := ae_lt_top hD (hMass ▸ ENNReal.natCast_ne_top b.particles)
  rw [canonicalStaticFieldTiltedOccupation_eq_cut b v T hf hC hZ]
  change (∫ p, ∑ i, f (X i p) ∂ν) = _
  rw [integral_finsetSum _ (fun i _ ↦ hObsInt i)]
  calc
    _ = ∑ i, ∫ x, f x ∂ν.map (X i) :=
      Finset.sum_congr rfl fun i _ ↦ (integral_map_of_stronglyMeasurable (hX i) hf.stronglyMeasurable).symm
    _ = ∫ x, f x ∂volume.withDensity D := by
      rw [← hLaw, integral_finsetSum_measure (fun i _ ↦ hInt i)]
    _ = _ := by
      change (∫ x, f x ∂volume.withDensity D) = ∫ x, f x * (D x).toReal
      rw [integral_withDensity_eq_integral_toReal_smul hD hFin]
      simp only [smul_eq_mul, mul_comm]

end PhaseMarginal

/-- The excess of a spectral trial satisfying the tilted Gibbs identity is
the sector excess computed from the static-field loop weights. -/
theorem staticFieldSectorExcess_eq_spectralTrial_of_gibbs (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (s μ : ℝ) (j : Fin (b.particles + 1))
    (trial : SectorSpectralTrial (b.withParticles j) v)
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T)
    (hGibbs : trial.energy - T.val * trial.entropy -
      s * (∫ x, f x * (canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f s x).toReal) =
        -T.val * Real.log (canonicalStaticFieldLoopMeasure (b.withParticles j) v T f s univ).toReal) :
    staticFieldSectorExcess b v T f s μ j =
      trial.energy - T.val * trial.entropy - canonicalFreeEnergy b v T +
        μ * ((b.particles : ℝ) - j.val) := by
  have hMean := canonicalStaticFieldTiltedOccupation_eq_cut (b.withParticles j) v T hf hC hZj s
  have hDensity := canonicalStaticFieldTiltedOccupation_eq_density (b.withParticles j) v T hf hC hZj s
  apply staticFieldSectorExcess_eq_spectralTrial b v T hf hC s μ j trial hZj hMean
  simpa only [← hMean, hDensity] using hGibbs

end
end BoseEinstein
