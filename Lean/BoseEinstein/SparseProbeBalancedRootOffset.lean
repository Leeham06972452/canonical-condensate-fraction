import BoseEinstein.SparseProbeWarmBathRootAverage

/-! Parameterize the uniform new root by a shared fine-site index and
a shared offset in one probe. -/

namespace BoseEinstein

open Set MeasureTheory OAI.HardSphere
open scoped ENNReal

open private measurePreserving_torus_add_right from BoseEinstein.UniformRootContact

noncomputable section

/-- The same probe shape translated to a particular fine site. -/
def sparseProbeShiftedCore (L : SideLength) (D : Set (Torus L)) (c : Torus L) : Set (Torus L) :=
  (fun x ↦ x - c) ⁻¹' D

theorem measurableSet_sparseProbeShiftedCore (L : SideLength) {D : Set (Torus L)} (hD : MeasurableSet D)
    (c : Torus L) : MeasurableSet (sparseProbeShiftedCore L D c) :=
  hD.preimage (measurable_id.sub_const c)

theorem sparseProbe_map_restrict_rootOffset (L : SideLength) {D : Set (Torus L)} (hD : MeasurableSet D) (c : Torus L) :
    ((volume : Measure (Torus L)).restrict D).map (fun x ↦ x + c) =
      (volume : Measure (Torus L)).restrict (sparseProbeShiftedCore L D c) := by
  let S := sparseProbeShiftedCore L D c
  let e (x : Torus L) := x + c
  have he := measurePreserving_torus_add_right L c
  ext V hV
  rw [Measure.map_apply he.measurable hV, Measure.restrict_apply (he.measurable hV), Measure.restrict_apply hV]
  have hVS : MeasurableSet (V ∩ S) := hV.inter (measurableSet_sparseProbeShiftedCore L hD c)
  have hPull : e ⁻¹' V ∩ D = e ⁻¹' (V ∩ S) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, S, e, sparseProbeShiftedCore, add_sub_cancel_right]
  rw [hPull]
  exact he.measure_preimage hVS.nullMeasurableSet

/-- The same index and within-probe offset law can be used in every
coarse cell containing one translate per fine-site index. -/
theorem sparseProbe_lintegral_from_balancedRootOffset {Q : Type*} [Fintype Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] (L : SideLength) {D : Set (Torus L)} (hD : MeasurableSet D)
    (center : Q → Torus L) (hDisj : Pairwise (fun i j ↦ Disjoint
      (sparseProbeShiftedCore L D (center i)) (sparseProbeShiftedCore L D (center j))))
    {f : Torus L → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in (⋃ i, sparseProbeShiftedCore L D (center i)), f y =
      ∫⁻ p, f (p.2 + center p.1) ∂(Measure.count : Measure Q).prod ((volume : Measure (Torus L)).restrict D) := by
  let μ := (volume : Measure (Torus L)).restrict D
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_lt_top _ _).ne
  have hF : Measurable (fun p : Q × Torus L ↦ f (p.2 + center p.1)) :=
    hf.comp (measurable_snd.add ((measurable_of_countable center).comp measurable_fst))
  have hCore (i : Q) := measurableSet_sparseProbeShiftedCore L hD (center i)
  rw [lintegral_iUnion hCore hDisj, lintegral_prod _ hF.aemeasurable, lintegral_count]
  apply tsum_congr
  intro i
  rw [← sparseProbe_map_restrict_rootOffset L hD (center i)]
  exact lintegral_map hf (measurePreserving_torus_add_right L (center i)).measurable

end
end BoseEinstein
