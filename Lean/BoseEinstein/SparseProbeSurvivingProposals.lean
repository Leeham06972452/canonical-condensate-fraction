import BoseEinstein.StaticProbeRootSurvivalLoss
import BoseEinstein.SparseSiteTorusEnvelope

/-! Uniform field loss for the physical direct proposals and the remaining bath loss. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OpenArmFreezeContext
open scoped ENNReal

open private rootLiveArmCoordinate rootDirectLift from BoseEinstein.StaticProbeRootDirectWindings
open private staticProbeCenteredDisplacement from BoseEinstein.StaticProbeRootCenteredGeometry
open private staticProbeRootLiveAction_nonneg norm_staticProbeRootLiveAction_le
  measurable_staticProbeRootDirectSample_at_root from BoseEinstein.StaticProbeRootSurvivalLoss

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

private theorem measurable_staticProbeRootAnchor (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (d : Fin 2) :
    Measurable (fun e : SubperiodFrozenMarkExterior b (Frozen root) ↦ staticProbeRootAnchor b τ σ root e.1.1 d) :=
  (measurable_pi_apply _).comp ((measurable_subperiodHalfAt d).fst.comp measurable_fst.fst.snd)

/-- The centered lift is jointly measurable in the exterior and the proposed root. -/
theorem measurable_staticProbeRootCenteredEnd_joint (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (d : Fin 2) :
    Measurable (fun p : SubperiodFrozenMarkExterior b (Frozen root) × Torus b.side ↦
      staticProbeRootCenteredEnd b τ σ root p.1 d p.2) := by
  let a (p : SubperiodFrozenMarkExterior b (Frozen root) × Torus b.side) :=
    staticProbeRootAnchor b τ σ root p.1.1.1 d
  have ha : Measurable a := (measurable_staticProbeRootAnchor b τ σ root d).comp measurable_fst
  change Measurable (fun p ↦ localTorusPositionLift b.side (a p) + staticProbeCenteredDisplacement b.side (a p) p.2)
  apply ((measurePreserving_localTorusPositionLift b.side).measurable.comp ha).add
  apply Measurable.of_eval
  intro j
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc b.side.val (-b.side.val / 2)).measurable.comp
    (((measurable_pi_apply j).comp measurable_snd).sub ((measurable_pi_apply j).comp ha)))

set_option maxHeartbeats 700000 in
theorem measurable_staticProbeRootCenteredEnd (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2) :
    Measurable (staticProbeRootCenteredEnd b τ σ root e d) :=
  (measurable_staticProbeRootCenteredEnd_joint b τ σ root d).comp measurable_prodMk_left

private theorem measurable_staticProbeDirectBridgeAction (L : SideLength) (t : ℝ)
    (a z : Point) {f : Torus L → ℝ≥0∞} (hf : Measurable f) :
    Measurable (staticProbeDirectBridgeAction L t f a z) :=
  (measurable_katoTorusPathAction L t hf).comp ((measurable_openArmPinnedSamplePath L t).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

/-- Each chosen Euclidean winding has expected scaled field action bounded
by a constant times the field strength, uniformly in both endpoints. -/
theorem exists_lintegral_staticProbeDirectBridgeAction_sparse_le {C : ℝ≥0∞}
    (hC : C ≠ ∞) {ν : ℝ} (hν : ν < 1) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧
      ∀ {ι : Type*} [Fintype ι] (L : SideLength) (z : ι → Torus L) {r K t : ℝ},
        0 < r → r ≤ K → 4 * K < L.val → 0 < t → t ≤ 4 * K ^ 2 →
        SparseTorusGrowth L z r K C ν →
        ∀ (ε : ℝ) (f : Torus L → ℝ≥0∞),
          (∀ x, f x ≤ ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope L r z x) →
          ∀ a y : Point, (∫⁻ β, staticProbeDirectBridgeAction L t f a y β ∂Bridge.law) ≤
            A * ENNReal.ofReal ε := by
  let d := 3 - ν
  let B := sparseTorusEnvelopeWeight * (C * ENNReal.ofReal (2 ^ ν))
  let M := B * ENNReal.ofReal (2 ^ ν)
  let D := 4 * (1 + (d / 2 - 1)⁻¹)
  let H := B + bridgeKatoGaussianConstant * M
  have hd : 2 < d := by dsimp [d]; linarith
  have hD : 0 ≤ D := by
    have : 0 < d / 2 - 1 := by linarith
    dsimp [D]
    positivity
  have hBfin : B ≠ ∞ := ENNReal.mul_ne_top sparseTorusEnvelopeWeight_ne_top
    (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
  have hMfin : M ≠ ∞ := ENNReal.mul_ne_top hBfin ENNReal.ofReal_ne_top
  have hHfin : H ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hBfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMfin⟩
  refine ⟨H * ENNReal.ofReal D, ENNReal.mul_ne_top hHfin ENNReal.ofReal_ne_top, ?_⟩
  intro ι _ L z r K t hr hrK hSide ht hT hz ε f hf a y
  let E := sparseTorusEnvelope L r z
  let s := ENNReal.ofReal (ε / r ^ 2)
  have hE := measurable_sparseTorusEnvelope L r z
  obtain ⟨hBound, hMass⟩ := sparseTorusEnvelope_bounds L z hr hrK hSide hz
  have hKato : (∫⁻ β, staticProbeDirectBridgeAction L t E a y β ∂Bridge.law) ≤
      H * ENNReal.ofReal (4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹)) :=
    lintegral_staticProbeDirectBridgeAction_le L ht hT hr (hr.le.trans hrK) hd a y hE B M hBound hMass
  have hAction (β : Bridge.Noise) : staticProbeDirectBridgeAction L t f a y β ≤
      s * staticProbeDirectBridgeAction L t E a y β := by
    have hMeas : Measurable (fun u : Time ↦ E (openArmPinnedSamplePath L t (a, y, β) u 0)) :=
      hE.comp (show Continuous (fun u : Time ↦ openArmPinnedSamplePath L t (a, y, β) u 0) by fun_prop).measurable
    unfold staticProbeDirectBridgeAction katoTorusPathAction
    rw [mul_left_comm, ← lintegral_const_mul _ hMeas]
    exact mul_le_mul_of_nonneg_left (lintegral_mono (fun _ ↦ hf _)) zero_le
  have hScale : s * ENNReal.ofReal (r ^ 2) = ENNReal.ofReal ε := by
    rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    field_simp
  calc
    _ ≤ ∫⁻ β, s * staticProbeDirectBridgeAction L t E a y β ∂Bridge.law := lintegral_mono hAction
    _ = s * ∫⁻ β, staticProbeDirectBridgeAction L t E a y β ∂Bridge.law :=
      lintegral_const_mul _ (measurable_staticProbeDirectBridgeAction L t a y hE)
    _ ≤ s * (H * ENNReal.ofReal (4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹))) :=
      mul_le_mul_of_nonneg_left hKato zero_le
    _ = (H * ENNReal.ofReal D) * ENNReal.ofReal ε := by
      have he : 4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹) = D * r ^ 2 := by dsimp only [D]; ring
      rw [he, ENNReal.ofReal_mul hD, ← hScale]
      ac_rfl

private theorem ofReal_staticProbeHalfOccupation_eq (b : Box) {t : ℝ} (ht : 0 ≤ t)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {M : ℝ} (hwM : ∀ x, |w x| ≤ M) (a y : Point) (β : Bridge.Noise) :
    ENNReal.ofReal (t * staticFieldHalfOccupation (b.withParticles 1) w
      (openArmPinnedSamplePath b.side t (a, y, β))) =
      staticProbeDirectBridgeAction b.side t (ENNReal.ofReal ∘ w) a y β := by
  let p := openArmPinnedSamplePath b.side t (a, y, β)
  let f (u : Time) := w (p u 0)
  have hf : Measurable f := hw.comp (show Continuous (fun u : Time ↦ p u 0) by fun_prop).measurable
  have hInt : Integrable f := Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun u ↦ by simpa only [f, Real.norm_eq_abs] using hwM (p u 0))
  have hNonneg : ∀ u, 0 ≤ f u := fun u ↦ hw₀ (p u 0)
  change ENNReal.ofReal (t * (∫ u : Time, ∑ i : Fin 1, w (p u i))) = _
  simp only [Fin.sum_univ_one]
  rw [ENNReal.ofReal_mul ht, ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hNonneg)]
  rfl

private theorem ofReal_staticProbeRootLiveAction_direct_eq (b : Box) {t : ℝ} (ht : 0 ≤ t)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {M : ℝ} (hwM : ∀ x, |w x| ≤ M)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (y₀ y₁ : Point)
    (β : Bridge.Noise × Bridge.Noise) :
    ENNReal.ofReal (staticProbeRootLiveAction b t root w
      (staticProbeRootDirectSample b τ σ root e y₀ y₁ β)) =
      staticProbeDirectBridgeAction b.side t (ENNReal.ofReal ∘ w)
        (localTorusPositionLift b.side (staticProbeRootAnchor b τ σ root e.1.1 0)) y₀ β.1 +
      staticProbeDirectBridgeAction b.side t (ENNReal.ofReal ∘ w)
        (localTorusPositionLift b.side (staticProbeRootAnchor b τ σ root e.1.1 1)) y₁ β.2 := by
  let θ := subperiodRootArmEquiv b root
  let a := staticProbeRootDirectSample b τ σ root e y₀ y₁ β
  let p₀ := rootDirectLift b τ σ root e 0 y₀ β.1
  let p₁ := rootDirectLift b τ σ root e 1 y₁ β.2
  have ha₀ : a (θ 0) = p₀ := by
    have h := (rootLiveArmCoordinate b root).apply_symm_apply (p₀, p₁)
    exact congrArg Prod.fst h
  have ha₁ : a (θ 1) = p₁ := by
    have h := (rootLiveArmCoordinate b root).apply_symm_apply (p₀, p₁)
    exact congrArg Prod.snd h
  change ENNReal.ofReal (staticProbeRootLiveAction b t root w a) = _
  unfold staticProbeRootLiveAction
  rw [← θ.sum_comp, Fin.sum_univ_two, ha₀, ha₁]
  have hNonneg (p : CanonicalSubperiodLift b) : 0 ≤ t * staticFieldHalfOccupation (b.withParticles 1) w
      (openArmPinnedSamplePath b.side t p.2) :=
    mul_nonneg ht (integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw₀ _))
  rw [ENNReal.ofReal_add (hNonneg p₀) (hNonneg p₁)]
  dsimp only [p₀, p₁, rootDirectLift]
  rw [ofReal_staticProbeHalfOccupation_eq b ht hw hw₀ hwM, ofReal_staticProbeHalfOccupation_eq b ht hw hw₀ hwM]

private theorem lintegral_staticProbeRootLiveAction_direct_le (b : Box) {t : ℝ} (ht : 0 ≤ t)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {M : ℝ} (hwM : ∀ x, |w x| ≤ M)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (y₀ y₁ : Point) {E : ℝ≥0∞}
    (hE : ∀ a y : Point, (∫⁻ β, staticProbeDirectBridgeAction b.side t (ENNReal.ofReal ∘ w) a y β ∂Bridge.law) ≤ E) :
    (∫⁻ β, ENNReal.ofReal (staticProbeRootLiveAction b t root w
      (staticProbeRootDirectSample b τ σ root e y₀ y₁ β)) ∂Bridge.law.prod Bridge.law) ≤ E + E := by
  let F (d : Fin 2) (y : Point) := staticProbeDirectBridgeAction b.side t (ENNReal.ofReal ∘ w)
    (localTorusPositionLift b.side (staticProbeRootAnchor b τ σ root e.1.1 d)) y
  have hF (d : Fin 2) (y : Point) : Measurable (F d y) :=
    measurable_staticProbeDirectBridgeAction _ _ _ _ hw.ennreal_ofReal
  calc
    _ = ∫⁻ β, F 0 y₀ β.1 + F 1 y₁ β.2 ∂Bridge.law.prod Bridge.law :=
      lintegral_congr (ofReal_staticProbeRootLiveAction_direct_eq b ht τ σ root hw hw₀ hwM e y₀ y₁)
    _ = (∫⁻ β, F 0 y₀ β ∂Bridge.law) + ∫⁻ β, F 1 y₁ β ∂Bridge.law := by
      change (∫⁻ β, (F 0 y₀ ∘ Prod.fst) β + (F 1 y₁ ∘ Prod.snd) β ∂Bridge.law.prod Bridge.law) = _
      rw [lintegral_add_left ((hF 0 y₀).comp measurable_fst)]
      simp only [Function.comp_apply]
      rw [(measurePreserving_fst (μ := Bridge.law) (ν := Bridge.law)).lintegral_comp (hF 0 y₀),
        (measurePreserving_snd (μ := Bridge.law) (ν := Bridge.law)).lintegral_comp (hF 1 y₁)]
    _ ≤ _ := add_le_add (hE _ _) (hE _ _)

private theorem staticProbeRootDirectProposal_real_univ (b : Box) (D : Set (Torus b.side)) :
    (staticProbeRootDirectProposal b D).real univ = (volume : Measure (Torus b.side)).real D := by
  rw [measureReal_def, staticProbeRootDirectProposal, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ, measure_univ (μ := Bridge.law.prod Bridge.law), mul_one, measureReal_def]

private theorem integral_staticProbeRootLiveAction_direct_le (b : Box) {t : ℝ} (ht : 0 ≤ t)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {M : ℝ} (hwM : ∀ x, |w x| ≤ M)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (D : Set (Torus b.side))
    {y₀ y₁ : Torus b.side → Point} (hy₀ : Measurable y₀) (hy₁ : Measurable y₁)
    {E : ℝ≥0∞} (hEfin : E ≠ ∞)
    (hE : ∀ a y : Point, (∫⁻ β, staticProbeDirectBridgeAction b.side t (ENNReal.ofReal ∘ w) a y β ∂Bridge.law) ≤ E) :
    (∫ p : Torus b.side × (Bridge.Noise × Bridge.Noise), staticProbeRootLiveAction b t root w
      (staticProbeRootDirectSample b τ σ root e (y₀ p.1) (y₁ p.1) p.2) ∂staticProbeRootDirectProposal b D) ≤
      (E + E).toReal * (volume : Measure (Torus b.side)).real D := by
  let μ := staticProbeRootDirectProposal b D
  have : IsFiniteMeasure μ := by unfold μ staticProbeRootDirectProposal; infer_instance
  let f (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) := staticProbeRootLiveAction b t root w
    (staticProbeRootDirectSample b τ σ root e (y₀ p.1) (y₁ p.1) p.2)
  have hf : Measurable f := (measurable_staticProbeRootLiveAction b t root hw).comp
    (measurable_staticProbeRootDirectSample_at_root b τ σ root e hy₀ hy₁)
  have hInt : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable (2 * t * M)
    (ae_of_all _ fun _ ↦ norm_staticProbeRootLiveAction_le b ht root hwM _)
  have hNonneg : ∀ p, 0 ≤ f p := fun _ ↦ staticProbeRootLiveAction_nonneg b ht root hw₀ _
  have hRhs : E + E ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hEfin, hEfin⟩
  calc
    (∫ p, f p ∂μ) = (∫⁻ p, ENNReal.ofReal (f p) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hNonneg) hInt.aestronglyMeasurable
    _ ≤ ((E + E) * (volume : Measure (Torus b.side)).restrict D univ).toReal := by
      have hFin : (∫⁻ p, ENNReal.ofReal (f p) ∂μ) ≠ ∞ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hNonneg)]
        exact ENNReal.ofReal_ne_top
      apply (ENNReal.toReal_le_toReal hFin (ENNReal.mul_ne_top hRhs (measure_ne_top _ _))).mpr
      unfold μ staticProbeRootDirectProposal
      rw [lintegral_prod _ hf.ennreal_ofReal.aemeasurable, ← lintegral_const]
      exact lintegral_mono (fun x ↦ lintegral_staticProbeRootLiveAction_direct_le b ht τ σ root hw hw₀ hwM e (y₀ x) (y₁ x) hE)
    _ = _ := by rw [ENNReal.toReal_mul, Measure.restrict_apply_univ, measureReal_def]

/-- The mass of new proposals that contact the frozen hard-sphere bath.
The root coordinate is measured in volume on the probe. -/
def staticProbeRootDirectBathContactMass (b : Box) (rad : {a : ℝ // 0 < a}) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (D : Set (Torus b.side))
    (y₀ y₁ : Torus b.side → Point) : ℝ :=
  (staticProbeRootDirectProposal b D).real
    ((fun p : Torus b.side × (Bridge.Noise × Bridge.Noise) ↦
      staticProbeRootDirectSample b τ σ root e (y₀ p.1) (y₁ p.1) p.2) ⁻¹'
        staticProbeRootBathClear b rad t τ σ root e.2)ᶜ

set_option maxHeartbeats 1200000 in
/-- The loss from the sparse repulsive field is uniform in the exterior and
the winding choices. The bath contact mass supplies the second loss. -/
theorem exists_staticProbeRootDirectSurvivingMass_sparse_lower {C : ℝ≥0∞}
    (hC : C ≠ ∞) {ν : ℝ} (hν : ν < 1) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {ι : Type*} [Fintype ι] (b : Box) (z : ι → Torus b.side) {r K t : ℝ},
        0 < r → r ≤ K → 4 * K < b.side.val → 0 < t → t ≤ 4 * K ^ 2 →
        SparseTorusGrowth b.side z r K C ν →
        ∀ (rad : {a : ℝ // 0 < a}) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
          {ε : ℝ} (_hε : 0 ≤ ε) {w : Torus b.side → ℝ}, Measurable w → (∀ x, 0 ≤ w x) →
          (∀ x, ENNReal.ofReal (w x) ≤ ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope b.side r z x) →
          ∀ (e : SubperiodFrozenMarkExterior b (Frozen root)) (D : Set (Torus b.side))
            {y₀ y₁ : Torus b.side → Point}, Measurable y₀ → Measurable y₁ →
            ENNReal.ofReal (max 0 ((1 - A * ε) * (volume : Measure (Torus b.side)).real D -
              staticProbeRootDirectBathContactMass b rad t τ σ root e D y₀ y₁)) ≤
              staticProbeRootDirectSurvivingMass b (.hardSphere rad) t τ σ root w e D y₀ y₁ (fun _ ↦ 1) := by
  obtain ⟨A, hAfin, hDirect⟩ := exists_lintegral_staticProbeDirectBridgeAction_sparse_le hC hν
  refine ⟨A.toReal + A.toReal, add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  intro ι _ b z r K t hr hrK hSide ht hT hz rad τ σ root ε hε w hw hw₀ hwSparse e D y₀ y₁ hy₀ hy₁
  let B := sparseTorusEnvelopeWeight * (C * ENNReal.ofReal (2 ^ ν))
  let M := ENNReal.ofReal (ε / r ^ 2) * B
  have hBfin : B ≠ ∞ := ENNReal.mul_ne_top sparseTorusEnvelopeWeight_ne_top
    (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
  have hMfin : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin
  obtain ⟨hBound, _⟩ := sparseTorusEnvelope_bounds b.side z hr hrK hSide hz
  have hwM (x) : |w x| ≤ M.toReal := by
    rw [abs_of_nonneg (hw₀ x), ← ENNReal.toReal_ofReal (hw₀ x)]
    exact ENNReal.toReal_mono hMfin ((hwSparse x).trans (mul_le_mul_of_nonneg_left (hBound x) zero_le))
  let μ := staticProbeRootDirectProposal b D
  have : IsFiniteMeasure μ := by unfold μ staticProbeRootDirectProposal; infer_instance
  let P (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) :=
    staticProbeRootDirectSample b τ σ root e (y₀ p.1) (y₁ p.1) p.2
  let clear := P ⁻¹' staticProbeRootBathClear b rad t τ σ root e.2
  have hClear : MeasurableSet clear := (measurable_staticProbeRootDirectSample_at_root b τ σ root e hy₀ hy₁)
    (measurableSet_staticProbeRootBathClear b rad t τ σ root e.2)
  have hMass : μ.real clear = (volume : Measure (Torus b.side)).real D -
      staticProbeRootDirectBathContactMass b rad t τ σ root e D y₀ y₁ := by
    have h := measureReal_add_measureReal_compl (μ := μ) hClear
    rw [staticProbeRootDirectProposal_real_univ b D] at h
    change μ.real clear + staticProbeRootDirectBathContactMass b rad t τ σ root e D y₀ y₁ = _ at h
    linarith only [h]
  have hEfin : A * ENNReal.ofReal ε ≠ ∞ := ENNReal.mul_ne_top hAfin ENNReal.ofReal_ne_top
  have hField := integral_staticProbeRootLiveAction_direct_le b ht.le τ σ root hw hw₀ hwM e D hy₀ hy₁
    hEfin (hDirect b.side z hr hrK hSide ht hT hz ε (ENNReal.ofReal ∘ w) hwSparse)
  rw [ENNReal.toReal_add hEfin hEfin, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε] at hField
  refine (ENNReal.ofReal_le_ofReal (max_le_max le_rfl ?_)).trans
    (ofReal_staticProbeRootDirectSurvivalLoss_le b rad ht.le τ σ root hw hw₀ hwM e D hy₀ hy₁)
  change _ ≤ μ.real clear - ∫ p, staticProbeRootLiveAction b t root w (P p) ∂μ
  rw [hMass]
  linear_combination hField

end
end BoseEinstein
