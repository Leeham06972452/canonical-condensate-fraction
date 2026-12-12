import BoseEinstein.SparseProbeOccupation
import BoseEinstein.SparseProbeGrowingReadout
import BoseEinstein.SparseFieldColdNormalizedOneBody

/-! Read the retained-root gain in the physical quarter-cell occupation. -/

namespace BoseEinstein

open MeasureTheory Set
open GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OAI.PeriodicCutoff
open scoped Classical ENNReal

open private meshCoordinate meshCoordinate_projects torusTrimmedMeshInterval torusMeshWidth_pos
  from BoseEinstein.TorusUniformMesh
open private canonicalStaticFieldLoopMeasure_scale from BoseEinstein.SparseFieldTiltedStationarity
open private measurable_canonicalStaticFieldCutOneBodyDensity' from BoseEinstein.SparseFieldColdNormalizedOneBody

noncomputable section

/-- The half-open quarter-cells used in disjoint replant counts lie inside
the closed quarter-cells tested by the pressure barrier. -/
theorem sparseProbeQuarterRegion_subset_coldProbeHalfRegion
    (L : SideLength) {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) :
    sparseProbeRegion L S (1 / 4) ⊆
      coldProbeHalfRegion L S (torusMeshCenter L) (torusMeshWidth L m / 4) := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := (mem_sparseProbeRegion_iff L S _ x).mp hx
  refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, ?_⟩⟩
  apply mem_univ_pi.mpr
  intro j
  let d := torusMeshWidth L m
  have hd : 0 < d := torusMeshWidth_pos L hm
  have hdL : d ≤ L.val := div_le_self L.property.le (by exact_mod_cast Nat.succ_le_of_lt hm)
  have hj := mem_univ_pi.mp hxi j
  change meshCoordinate L (x j) ∈ Ioc (d * ((i j).val + (1 - 1 / 4) / 2))
    (d * ((i j).val + 1 - (1 - 1 / 4) / 2)) at hj
  let q := meshCoordinate L (x j) - d * ((i j).val + 1 / 2)
  have hq : |q| ≤ d / 8 := by
    apply abs_le.mpr
    constructor <;> dsimp only [q] <;> nlinarith only [hj.1, hj.2]
  have hNorm : ‖(q : AddCircle L.val)‖ = |q| :=
    (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
      (by rw [abs_of_pos L.property]; linarith only [hq, hdL, L.property])
  have hDist : dist (x j) (torusMeshCenter L i j) = ‖(q : AddCircle L.val)‖ := by
    rw [dist_eq_norm, show x j - torusMeshCenter L i j = (q : AddCircle L.val) by
      simp only [q, d, AddCircle.coe_sub, meshCoordinate_projects, torusMeshCenter]]
  exact Metric.mem_closedBall.mpr (by rw [hDist, hNorm]; linarith only [hq])

set_option maxHeartbeats 1400000 in
private theorem canonicalStaticFieldCutOneBodyDensity_scale' (b : Box) (v : Interaction)
    (T : Temperature) (f : Torus b.side → ℝ) (a : ℝ) :
    canonicalStaticFieldCutOneBodyDensity b v T (fun x ↦ a * f x) (-1) =
      canonicalStaticFieldCutOneBodyDensity b v T f (-a) := by
  have hK : staticFieldEndpointKernel b v (T.val⁻¹ / 2) (fun x ↦ a * f x) ((-1 : ℝ) / T.val / 2) =
      staticFieldEndpointKernel b v (T.val⁻¹ / 2) f (-a / T.val / 2) := by
    have hW : staticFieldHalfWeight b (fun x ↦ a * f x) ((-1 : ℝ) / T.val / 2) =
        staticFieldHalfWeight b f (-a / T.val / 2) := by
      funext ω
      simp only [staticFieldHalfWeight, staticFieldHalfOccupation, ← Finset.mul_sum, integral_const_mul]
      congr 2
      ring
    exact congrArg (fun W : ConfigurationPath b.particles b.side → ℝ≥0∞ ↦
      bridgeEndpointKernel b (T.val⁻¹ / 2) (fun ω ↦ interactionPathWeight b v (T.val⁻¹ / 2) ω * W ω)) hW
  have hZ := canonicalStaticFieldLoopMeasure_scale b v T f (-a)
  rw [neg_neg] at hZ
  funext x
  unfold canonicalStaticFieldCutOneBodyDensity canonicalStaticFieldCutConfigurationDensity
  apply Finset.sum_congr rfl
  intro root _
  apply lintegral_congr
  intro U
  apply lintegral_congr
  intro Y
  unfold canonicalStaticFieldEndpointDensity
  simp only [hZ, hK]

/-- The spatial real-valued pressure test is precisely the mass of the
diagonal one-body cut measure on its field support. -/
theorem integral_indicator_staticFieldCutOneBodyDensity_eq (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (s : ℝ) :
    let f := D.indicator (fun _ ↦ (1 : ℝ))
    (∫ x, f x * (canonicalStaticFieldCutOneBodyDensity b v T f s x).toReal) =
      (∫⁻ x in D, canonicalStaticFieldCutOneBodyDensity b v T f s x).toReal := by
  intro f
  let ρ := canonicalStaticFieldCutOneBodyDensity b v T f s
  let ν := canonicalStaticFieldTiltedLaw b v T f s
  have hf : Measurable f := measurable_const.indicator hD
  have hf₁ (x) : |f x| ≤ 1 := by by_cases h : x ∈ D <;> simp [f, h]
  have hρ : Measurable ρ := measurable_canonicalStaticFieldCutOneBodyDensity' b v T hf s
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure b v T)
    (measurable_canonicalStaticFieldOccupation b T hf) (abs_canonicalStaticFieldOccupation_le b T hf₁) (s / T.val)
  let X (i : Fin b.particles) (p : CanonicalLoopSample b) := p.2.1.1 i
  have hLaw : (∑ i, ν.map (X i)) = volume.withDensity ρ :=
    map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hf hf₁ hZ s
  have hFin : (∫⁻ x in D, ρ x) ≠ ∞ := by
    rw [← withDensity_apply _ hD, ← hLaw, Measure.finsetSum_apply]
    exact ENNReal.sum_ne_top.mpr (fun i _ ↦ measure_ne_top (ν.map (X i)) D)
  calc
    _ = ∫ x, D.indicator (fun y ↦ (ρ y).toReal) x := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by by_cases h : x ∈ D <;> simp [ρ, f, h]
    _ = ∫ x in D, (ρ x).toReal := integral_indicator hD
    _ = _ := integral_toReal hρ.aemeasurable (ae_lt_top hρ hFin)

set_option maxHeartbeats 1650000 in
/-- The physical branch gains imply the real quarter-cell occupation
bound at the original coupling. -/
theorem quarterRetained_density_le_of_branchGains (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) (ε density : ℝ) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    (gain : Equiv.Perm (Fin b.particles) → Equiv.Perm (Fin b.particles) → ℝ≥0∞)
    (hBranch : let radius := torusMeshWidth b.side m
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let w := fun x ↦ (ε / radius ^ 2) * inner.indicator (fun _ ↦ (1 : ℝ)) x
      ∀ τ σ, gain τ σ ≤ ∫⁻ p,
        ENNReal.ofReal (cutProbeCount b (sparseProbeRegion b.side S (1 / 4)) p.1.1.2)
        ∂staticProbeSubperiodLiftedBranch b v l hr τ σ w)
    (hSupply : let radius := torusMeshWidth b.side m
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let w := fun x ↦ (ε / radius ^ 2) * inner.indicator (fun _ ↦ (1 : ℝ)) x
      let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
      let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
      ENNReal.ofReal (density * (volume : Measure (Torus b.side)).real inner) ≤
        (Z⁻¹ * c ^ 2) * (∑ τ, ∑ σ, gain τ σ)) :
    let radius := torusMeshWidth b.side m
    let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
    let f := inner.indicator (fun _ ↦ (1 : ℝ))
    density * (volume : Measure (Torus b.side)).real inner ≤ ∫ x, f x *
      (canonicalStaticFieldCutOneBodyDensity b v T f (-(ε / radius ^ 2)) x).toReal := by
  intro radius inner f
  let s := ε / radius ^ 2
  let w := fun x ↦ s * f x
  have hInner : MeasurableSet inner := measurableSet_coldProbeHalfRegion _ _ _ _
  have hf : Measurable f := measurable_const.indicator hInner
  have hw : Measurable w := measurable_const.mul hf
  have hwC (x) : |w x| ≤ |s| := by
    by_cases h : x ∈ inner <;> simp [w, f, h]
  have hRaw := hSupply.trans
    (lintegral_sparseProbeRegion_cutDensity_ge_subperiodBranchGains b v T hZ hl hr ht hw hwC S (1 / 4)
      gain hBranch)
  have hSet : sparseProbeRegion b.side S (1 / 4) ⊆ inner :=
    sparseProbeQuarterRegion_subset_coldProbeHalfRegion b.side hm S
  let ρ := canonicalStaticFieldCutOneBodyDensity b v T f (-s)
  have hρ : canonicalStaticFieldCutOneBodyDensity b v T w (-1) = ρ :=
    canonicalStaticFieldCutOneBodyDensity_scale' b v T f s
  have hBound : ENNReal.ofReal (density * (volume : Measure (Torus b.side)).real inner) ≤
      ∫⁻ x in inner, ρ x := hRaw.trans (by rw [hρ]; exact lintegral_mono_set hSet)
  have hf₁ (x) : |f x| ≤ 1 := by by_cases h : x ∈ inner <;> simp [f, h]
  let ν := canonicalStaticFieldTiltedLaw b v T f (-s)
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure b v T)
    (measurable_canonicalStaticFieldOccupation b T hf) (abs_canonicalStaticFieldOccupation_le b T hf₁) (-s / T.val)
  let X (i : Fin b.particles) (p : CanonicalLoopSample b) := p.2.1.1 i
  have hLaw : (∑ i, ν.map (X i)) = volume.withDensity ρ :=
    map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hf hf₁ hZ (-s)
  have hFin : (∫⁻ x in inner, ρ x) ≠ ∞ := by
    rw [← withDensity_apply _ hInner, ← hLaw, Measure.finsetSum_apply]
    exact ENNReal.sum_ne_top.mpr (fun i _ ↦ measure_ne_top (ν.map (X i)) inner)
  rw [integral_indicator_staticFieldCutOneBodyDensity_eq b v T hZ hInner]
  exact le_trans (le_max_right 0 _) (by
    simpa only [ENNReal.toReal_ofReal', max_comm] using ENNReal.toReal_mono hFin hBound)

end
end BoseEinstein
