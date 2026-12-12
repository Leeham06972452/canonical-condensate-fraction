import BoseEinstein.LocalEquilibriumStationaryLimit

/-! # Measurable extension of locally uniformly continuous dense samples -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- A function on a dense subset of a metric space that is uniformly
continuous on some neighborhood of each point extends continuously to the
whole space when its target is complete. -/
theorem exists_continuousMap_extension_of_local_uniformContinuousOn
    {E F : Type*} [MetricSpace E] [MetricSpace F] [CompleteSpace F]
    {D : Set E} (hD : Dense D) (f : D → F)
    (hLocal : ∀ x : E, ∃ r > (0 : ℝ),
      UniformContinuousOn f ((Subtype.val : D → E) ⁻¹' Metric.ball x r)) :
    ∃ g : ContinuousMap E F, ∀ x : D, g x = f x := by
  have hLimit (x : E) : ∃ y, Tendsto f (comap (Subtype.val : D → E) (𝓝 x)) (𝓝 y) := by
    let l := (𝓝 x).comap (Subtype.val : D → E)
    let _ : l.NeBot := hD.comap_val_nhds_neBot x
    obtain ⟨r, hr, hU⟩ := hLocal x
    have hC : Cauchy (map f l) := by
      refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hMod⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
      let s := min r (δ / 3)
      have hs : 0 < s := lt_min hr (by positivity)
      let V := (Subtype.val : D → E) ⁻¹' Metric.ball x s
      have hV : V ∈ l := preimage_mem_comap (Metric.ball_mem_nhds x hs)
      refine ⟨f '' V, mem_map.mpr (mem_of_superset hV fun y hy ↦ mem_image_of_mem f hy), ?_⟩
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      have hy' : dist (y : E) x < s := hy
      have hz' : dist (z : E) x < s := hz
      apply hMod y (hy'.trans_le (min_le_left _ _)) z (hz'.trans_le (min_le_left _ _))
      change dist (y : E) z < δ
      have hTri := dist_triangle_right (y : E) (z : E) x
      linarith [hy'.trans_le (min_le_right _ _), hz'.trans_le (min_le_right _ _)]
    exact cauchy_iff_exists_le_nhds.mp hC
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    obtain ⟨r, hr, hU⟩ := hLocal (x : E)
    exact hU.continuousOn.continuousAt
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  exact ⟨⟨hD.extend f, hD.continuous_extend hLimit⟩, fun x ↦ hD.extend_eq hf x⟩

/-- On a measurable set of good samples, a dense random field extends to
a measurable random continuous field. The result preserves every dense
coordinate on the good set. -/
theorem exists_measurable_continuousField_extension
    {Ω : Type*} [MeasurableSpace Ω] {D : Set Position} (hD : Dense D)
    (X : D → Ω → ℂ) (hX : ∀ x, Measurable (X x))
    {G : Set Ω} (hG : MeasurableSet G)
    (hLocal : ∀ ω ∈ G, ∀ x : Position, ∃ r > (0 : ℝ),
      UniformContinuousOn (fun x : D ↦ X x ω) ((Subtype.val : D → Position) ⁻¹' Metric.ball x r)) :
    ∃ Y : Ω → ContinuousMap Position ℂ, Measurable Y ∧ ∀ ω ∈ G, ∀ x : D, Y ω x = X x ω := by
  classical
  have hSample (ω : Ω) (hω : ω ∈ G) : ∃ g : ContinuousMap Position ℂ, ∀ x : D, g x = X x ω :=
    exists_continuousMap_extension_of_local_uniformContinuousOn hD _ (hLocal ω hω)
  let Y (ω : Ω) := if hω : ω ∈ G then Classical.choose (hSample ω hω) else 0
  have hY (ω : Ω) (hω : ω ∈ G) (x : D) : Y ω x = X x ω := by
    simp only [Y, dite_eq_left hω]
    exact (Classical.choose_spec (hSample ω hω)) x
  refine ⟨Y, ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_, hY⟩
  let l := (𝓝 x).comap (Subtype.val : D → Position)
  let _ : l.NeBot := hD.comap_val_nhds_neBot x
  obtain ⟨s, hs⟩ := Filter.exists_seq_tendsto l
  have hSX : Tendsto (fun n ↦ (s n : Position)) atTop (𝓝 x) :=
    (tendsto_comap_iff.mp hs)
  refine measurable_of_tendsto_metrizable (fun n ↦ (hX (s n)).indicator hG) ?_
  apply tendsto_pi_nhds.mpr
  intro ω
  by_cases hω : ω ∈ G
  · have h := ((Y ω).continuous.tendsto x).comp hSX
    change Tendsto (fun n ↦ Y ω (s n)) atTop (𝓝 (Y ω x)) at h
    simpa only [hY ω hω, indicator_of_mem hω] using h
  · simp only [indicator_of_notMem hω, Y, dite_eq_right hω, ContinuousMap.zero_apply]
    exact tendsto_const_nhds

/-- A countable measurable dense field with almost surely locally Hölder
samples has a measurable continuous extension. The full-measure event
and modifications are constructed from the same sample coordinates. -/
theorem exists_measurable_continuousField_extension_of_ae_local_holder
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {D : Set Position} [Countable D]
    (hD : Dense D) (X : D → Ω → ℂ) (hX : ∀ x, Measurable (X x))
    {a : ℝ} (ha : 0 < a)
    (hHolder : ∀ᵐ ω ∂ρ, ∀ R : ℕ, ∃ K : ℕ, ∀ x y : D,
      ‖(x : Position)‖ ≤ R → ‖(y : Position)‖ ≤ R →
      dist (X x ω) (X y ω) ≤ (K : ℝ) * dist (x : Position) y ^ a) :
    ∃ Y : Ω → ContinuousMap Position ℂ, Measurable Y ∧
      ∀ᵐ ω ∂ρ, ∀ x : D, Y ω x = X x ω := by
  let G := {ω | ∀ R : ℕ, ∃ K : ℕ, ∀ x y : D,
    ‖(x : Position)‖ ≤ R → ‖(y : Position)‖ ≤ R →
    dist (X x ω) (X y ω) ≤ (K : ℝ) * dist (x : Position) y ^ a}
  have hG : MeasurableSet G := by
    dsimp only [G]
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    refine MeasurableSet.iInter fun R ↦ MeasurableSet.iUnion fun K ↦
      MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun y ↦ ?_
    by_cases hx : ‖(x : Position)‖ ≤ R
    · by_cases hy : ‖(y : Position)‖ ≤ R
      · simpa [hx, hy] using
          (measurableSet_le ((hX x).dist (hX y)) measurable_const :
            MeasurableSet {ω | dist (X x ω) (X y ω) ≤ (K : ℝ) * dist (x : Position) y ^ a})
      · simp [hy]
    · simp [hx]
  have hLocal (ω : Ω) (hω : ω ∈ G) (p : Position) :
      ∃ r > (0 : ℝ), UniformContinuousOn (fun x : D ↦ X x ω)
        ((Subtype.val : D → Position) ⁻¹' Metric.ball p r) := by
    obtain ⟨R, hR⟩ := exists_nat_gt (‖p‖ + 1)
    obtain ⟨K, hK⟩ := hω R
    have hWithin (x : D) (hx : (x : Position) ∈ Metric.ball p 1) : ‖(x : Position)‖ ≤ R := by
      have hTri := dist_triangle (x : Position) p 0
      rw [dist_zero_right, dist_zero_right] at hTri
      have hxp := Metric.mem_ball.mp hx
      linarith
    refine ⟨1, zero_lt_one, Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ?_⟩
    have hT : Tendsto (fun t : ℝ ↦ (K : ℝ) * t ^ a) (𝓝 0) (𝓝 0) := by
      have hC := Real.continuousAt_rpow_const 0 a (Or.inr ha.le)
      simpa only [Real.zero_rpow ha.ne', mul_zero] using hC.tendsto.const_mul (K : ℝ)
    obtain ⟨δ, hδ, hMod⟩ := Metric.eventually_nhds_iff.mp (hT.eventually_lt_const hε)
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ (hK x y (hWithin x hx) (hWithin y hy)).trans_lt ?_⟩
    apply hMod
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hxy
  obtain ⟨Y, hY, hEq⟩ := exists_measurable_continuousField_extension hD X hX hG hLocal
  exact ⟨Y, hY, hHolder.mono fun ω hω ↦ hEq ω hω⟩

end
end BoseEinstein
