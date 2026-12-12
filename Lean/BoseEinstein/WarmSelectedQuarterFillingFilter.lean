import BoseEinstein.WarmSelectedNativeLowerCoarseUpper

/-! Uniform selected-layout filling from filterwise physical comparisons. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open scoped Classical Topology

noncomputable section

/-- One actual test in the ordered warm filling claim. -/
structure WarmSelectedQuarterFillingTest (coarseFactor base : ℕ) (ζ gain nominal : ℝ)
    (b : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) where
  mesh : RoundedCondensateMesh (base : ℝ) (4 * (coarseFactor : ℝ) * K) nominal b.side.val
  witness : Finset GoodSiteWitness.Position
  balanced : BalancedPeriodicSites (base ^ mesh.coarseLevel) (base ^ mesh.fineLevel)
    (4 * K / torusMeshWidth b.side mesh.siteCount) ζ witness
  valid : ∀ x ∈ witness, ∀ d, x d < mesh.siteCount
  p : ℕ
  coarse : Finset (Child p)
  nonempty : coarse.Nonempty
  fiber : ℕ
  sites : coarse × Fin fiber ↪ Child mesh.siteCount
  coarseLo : 4 * K ≤ torusMeshWidth b.side p
  selectedLo : 4 * (coarseFactor : ℝ) * K ≤ torusMeshWidth b.side p
  coarseHi : torusMeshWidth b.side p ≤ 4 * ((coarseFactor * base : ℕ) : ℝ) * K
  sites_eq : Finset.univ.map sites = subperiodWitnessSites witness valid
  home : ∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val
  separated : Pairwise (fun i j : coarse ↦ 30 * torusMeshWidth b.side p ≤
    torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val))
  sector : Fin (b.particles + 1)
  active : let w := sparseProbeQuarterField b.side (subperiodWitnessSites witness valid) gain
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ sector

/-- The original terminal population floor of a selected test. -/
def WarmSelectedQuarterFillingTest.fills {coarseFactor base : ℕ} {ζ gain nominal : ℝ}
    {b : Box} {v : Interaction} {T : Temperature} {K μ : ℝ}
    (s : WarmSelectedQuarterFillingTest coarseFactor base ζ gain nominal b v T K μ) (floor : ℝ) : Prop :=
  let w := sparseProbeQuarterField b.side (subperiodWitnessSites s.witness s.valid) gain
  let B := b.withParticles s.sector
  floor * ((s.coarse.card : ℝ) * torusMeshWidth b.side s.p ^ 3) ≤
    ∫ x, canonicalTerminalCount B (exchangeCoarseMeshRegion b.side s.coarse) (fun _ ↦ univ) x
      ∂canonicalStaticFieldTiltedLaw B v T w (-1)

set_option maxHeartbeats 3200000 in
/-- A filterwise filling comparison yields all the native rounded layout
tests in both ordered physical limits. -/
theorem eventually_warmSelectedQuarterActiveCoarseFilling_of_testFilters
    (coarseFactor base : ℕ) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (ζ gain δ thermal : ℝ)
    (hFill : ∀ nominal ≥ (1 : ℝ), ∀ {I : Type} (l : Filter I) [NeBot l]
      (index : I → ℕ × Box), Tendsto index l (volumeThenDilute atTop ρ) →
      ∀ s : ∀ a : I,
        let i := (index a).1
        let b := scaledBox (hρ i) (index a).2
        let w := v.densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        let K := densityDilationHealingLength v (hρ i)
        let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
        WarmSelectedQuarterFillingTest coarseFactor base ζ gain nominal b w τ K μ,
      ∀ᶠ a in l, (s a).fills (thermal + δ / 2)) :
    EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (WarmSelectedQuarterActiveCoarseFilling (4 * (coarseFactor : ℝ))
        (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ thermal) := by
  unfold EventuallyWarmRoundedWitnesses
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with nominal hNominal
  let F := volumeThenDilute (atTop : Filter ℕ) ρ
  let Test (a : ℕ × Box) :=
    WarmSelectedQuarterFillingTest coarseFactor base ζ gain nominal (scaledBox (hρ a.1) a.2)
      (v.densityDilation (hρ a.1)) (densityDilationTemperature (hρ a.1) (T a.1))
      (densityDilationHealingLength v (hρ a.1))
      (108 / rescaledKineticCoefficient * (v.densityDilation (hρ a.1)).scatteringLength)
  have hAll : ∀ᶠ a in F, ∀ s : Test a, s.fills (thermal + δ / 2) := by
    by_contra h
    let S : Set (ℕ × Box) := {a | ∃ s : Test a, ¬ s.fills (thermal + δ / 2)}
    have hBad : ∃ᶠ a in F, a ∈ S :=
      (not_eventually.mp h).mono (fun _ ha ↦ not_forall.mp ha)
    obtain ⟨U, hU⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hBad)
    have hUS : S ∈ (U : Filter (ℕ × Box)) := (hU.trans inf_le_right) (mem_principal_self _)
    let l := comap (Subtype.val : S → ℕ × Box) (U : Filter (ℕ × Box))
    have hRange : range (Subtype.val : S → ℕ × Box) ∈ (U : Filter (ℕ × Box)) := by rwa [Subtype.range_coe]
    let _ : NeBot l := (inferInstance : NeBot (U : Filter (ℕ × Box))).comap_of_range_mem hRange
    have hIndex : Tendsto (Subtype.val : S → ℕ × Box) l F := map_comap_le.trans (hU.trans inf_le_left)
    let s (a : S) : Test a.val := Classical.choose a.property
    have hBad' (a : S) : ¬ (s a).fills (thermal + δ / 2) := Classical.choose_spec a.property
    obtain ⟨a, ha⟩ := (hFill nominal hNominal l (Subtype.val : S → ℕ × Box) hIndex s).exists
    exact hBad' a ha
  have hBoxes := (eventually_volumeThenDilute ρ).1 hAll
  filter_upwards [hBoxes] with i hi
  filter_upwards [hi] with box hb
  intro b w τ K μ mesh m r n N V hV hValid p fiber C sites hC H hHlo hSelected hHhi hSites hHome hSep j field B η hActive
  exact hb ⟨mesh, V, hV, hValid, p, C, hC, fiber, sites, hHlo, hSelected, hHhi, hSites, hHome, hSep, j, hActive⟩

end
end BoseEinstein
