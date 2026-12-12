import BoseEinstein.WarmTransportHeldUnaryFittedReroot

/-! Uniform physical normalized unaries on the actual retained held law. -/

namespace BoseEinstein

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportHeldEvent_selection from BoseEinstein.WarmTransportHeldUnaryComparison

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2400000

/-- The same tested Gaussian envelope applies to every moving home label
on the actual held law. All roots use their original physical arms and
the fitted positive representative of the retained stratum. -/
theorem exists_uniform_ae_warmTransportHeldSiteUnaryEnvelope {a b₀ η d₀ : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hη : 0 < η) (hd₀ : 0 < d₀) :
    ∃ M > 0, ∀ (b : Box) (k : ℕ) (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
      [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
      (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
      {l m n : ℕ}, 0 < m → 0 < n → ∀ (site : Fin 3 → Fin m) {w : ℝ},
      0 ≤ w → w < 1 / 2 → 0 ≤ clearance → clearance ≤ r → r = torusMeshWidth b.side m →
      let τ := s.armDuration.val
      let H := s.halfTime.val
      let width := torusTerminalCubeWidth b.side m n w
      let δ := ((4 * visitors + cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) / width ^ 3
      a * r ^ 2 ≤ τ → τ ≤ b₀ * r ^ 2 → τ ≤ b.side.val ^ 2 →
      d₀ * r ^ 3 ≤ width ^ 3 → δ ≤ 1 / 2 → 22 * r ≤ b.side.val / 2 →
      0 < reg → reg ≤ 1 → reg ^ (1 / 4 : ℝ) < H → reg ^ (1 / 4 : ℝ) ≤ τ / 4 →
      reg ^ (7 / 4 : ℝ) ≤ reg ^ (1 / 4 : ℝ) / 4 →
      6 * r * reg ^ (1 / 4 : ℝ) ≤ τ * (reg ^ (1 / 16 : ℝ) / 20) →
      6 * r * reg ^ (7 / 4 : ℝ) ≤ τ * (reg ^ (4 / 5 : ℝ) / 2) →
      confinementRange v ≤ reg ^ (4 / 5 : ℝ) → confinementRange v ≤ r →
      confinementRange v + 2 * reg ^ (4 / 5 : ℝ) ≤ 2 * r →
      confinementRange v + 2 * (reg ^ (1 / 16 : ℝ) / 10) < clearance →
      ∀ (quality : ℝ≥0∞),
      (∀ A A' : OAI.HardSphere.GaussianPacking.Point, openArmLiftedNorm (A' - A) ≤ 6 * r →
        OAI.HardSphere.Bridge.law (deletionArmGood τ (2 * H) A A' r reg (confinementRange v))ᶜ ≤ quality) →
      ENNReal.ofReal η ≤ 1 - (quality + s.openRootUnaryBathLoss reg visitors) →
      ∀ (q : ℝ) {sites : Set (Torus b.side)}, MeasurableSet sites →
      ∀ (mark : Fin (l + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
      (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen),
      let ρ := Measure.pi (fun _ : Fin (l + 1) ↦ (volume : Measure (Torus b.side)))
      let ν := s.warmTransportOrderedHeldMeasure t mark hRoot
      let w := s.warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill q
      let μ := (deletionExteriorMeasure ν ρ w).restrict (s.warmTransportClosedRetainedHeldEvent t mark hRoot r sites)
      let labels := s.warmTransportOrderedHomeLabels t mark hRoot hFrozen (torusMeshCell b.side site)
      let norm := s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill mark hRoot hFrozen
      ∀ᵐ a ∂μ, ∀ i ∈ labels a, ∀ x, norm i (a, x) ≤ M / r ^ 3 := by
  obtain ⟨M, hM, hEnv⟩ := exists_uniform_warmTransportPhysicalSiteUnaryEnvelope ha hb₀ hη hd₀
  refine ⟨M, hM, ?_⟩
  intro b k s t hExposed hExt hArm v r reg clearance cap visitors fill l m n hm hn site w hw₀ hw hs hsr hWidth
    τ H width δ hTime hTime' hSize hVolume hδ hSide hu hu₁ hBuffer hCap hFine hCoarseDrift hFineDrift
    hRange hRoom hδRoom hGap quality hQuality hBudget q sites hSites mark hRoot hFrozen ρ ν f μ labels norm
  let G := deletionOrderedRouteSupport mark
  let home := torusMeshCell b.side site
  let E := s.warmTransportOrderedClosedRoute t mark hRoot
  by_cases hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → j.val.1 ∉ G
  · have hFitted := s.ae_warmTransportHeld_exists_fitted_home_reroots t mark hRoot hFrozen v r reg clearance cap visitors
      fill hSelected q home sites hSites
    filter_upwards [hFitted] with u hU
    obtain ⟨p, hp⟩ := hU
    intro i hi x
    let t' := s.warmTransportHeldFreeRoot t mark hFrozen hSelected i
    let z := s.splitRootFreezeRecord t.frozen (mark i) (E.symm (u, p))
    obtain ⟨hHome, hClose, hFit, hPos⟩ := hp i hi
    let fixed := Finset.univ \ G
    have hFixed : fixed ⊆ Finset.univ.erase t'.root := by
      intro j hj
      obtain ⟨hAll, hNot⟩ := Finset.mem_sdiff.mp hj
      exact Finset.mem_erase.mpr ⟨fun he ↦ hNot (he ▸ (deletionOrderedRouteLabels mark i).property), hAll⟩
    have hBound := hEnv b k s t' v r reg clearance cap visitors fill hm hn site hw₀ hw hs hsr hWidth
      hTime hTime' hSize hVolume hδ hSide hu hu₁ hBuffer hCap hFine hCoarseDrift hFineDrift
      hRange hRoom hδRoom hGap quality hQuality hBudget q z.1 z.2 hHome hClose hFit hPos fixed hFixed
    have hRead := s.warmTransportOrderedUnary_eq_rerooted_fixed t mark hRoot hFrozen v r reg clearance cap visitors fill
      hSelected u p i
    change deletionNormalizedDensity volume
      (s.warmTransportOrderedClosedRouteUnary t mark hRoot v r reg clearance cap visitors fill hFrozen u i) x ≤ _
    rw [hRead]
    exact hBound.2.2 x
  · have hEmpty : s.warmTransportClosedRetainedHeldEvent t mark hRoot r sites = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun a ha ↦ hSelected (warmTransportHeldEvent_selection s t mark hRoot r sites ha)
    simp [μ, hEmpty]

end
end BoseEinstein
