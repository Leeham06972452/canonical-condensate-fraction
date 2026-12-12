import BoseEinstein.SelectedNativeLowerCoarseUpper
import BoseEinstein.SelectedLowerExchangeComparison

/-! Exact original Gibbs input and negligible excess along a selected test filter. -/
namespace BoseEinstein
namespace WarmSelectedQuarterFillingTest

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open scoped Classical Topology

noncomputable section

variable {coarseFactor base : ℕ} {ζ gain nominal : ℝ}
variable {b : Box} {v : Interaction} {T : Temperature} {K μ : ℝ}
variable (s : WarmSelectedQuarterFillingTest coarseFactor base ζ gain nominal b v T K μ)

theorem p_pos : 0 < s.p :=
  Nat.zero_lt_of_lt (s.nonempty.choose 0).isLt

/-- The actual side length on each auxiliary torus. -/
def height : SideLength :=
  ⟨torusMeshWidth b.side s.p, div_pos b.side.property (Nat.cast_pos.mpr s.p_pos)⟩

/-- The exact original quarter field on the selected probes. -/
def field : Torus b.side → ℝ :=
  sparseProbeQuarterField b.side (subperiodWitnessSites s.witness s.valid) gain

/-- Exact canonical active excess, in the original free energy units. -/
def excess : ℝ := staticFieldSectorExcess b v T s.field (-1) μ s.sector

/-- The actual terminal occupation of the selected large coarse cubes. -/
def count : ℝ :=
  let B := b.withParticles s.sector
  ∫ x, canonicalTerminalCount B (exchangeCoarseMeshRegion b.side s.coarse) (fun _ ↦ univ) x
    ∂canonicalStaticFieldTiltedLaw B v T s.field (-1)

theorem fills_iff (floor : ℝ) :
    s.fills floor ↔ floor * ((s.coarse.card : ℝ) * s.height.val ^ 3) ≤ s.count := Iff.rfl

theorem exists_originalInput (hGain : 0 ≤ gain) (hZ : 0 < interactionPartitionFunction b v T) :
    ∃ U : SectorSpectralTrial (b.withParticles s.sector) v,
      U.canonicalExchangeExcess T μ = s.excess ∧
      (∫ X, (localNumber (exchangeCoarseMeshRegion b.side s.coarse) X : ℝ) ∂U.exchangePositionMeasure) =
        s.count := by
  obtain ⟨U, hE, _, hRead, _⟩ := exists_exchangeFilling_activeQuarterPhysicalInput b v T
    (subperiodWitnessSites s.witness s.valid) hGain μ s.sector hZ s.active
  exact ⟨U, hE, hRead (measurableSet_exchangeCoarseMeshRegion b.side s.coarse)⟩

private theorem activeExcess_div_surface_le_of_meshEq (b : Box) (v : Interaction) (T : Temperature)
    {m n N p widthBase : ℕ} (hMesh : m = n * N) (hm : 0 < m) {K ζ : ℝ} (hK : 0 < K)
    (V : Finset GoodSiteWitness.Position)
    (hV : BalancedPeriodicSites n N (4 * K / torusMeshWidth b.side m) ζ V)
    (hValid : ∀ x ∈ V, ∀ j, x j < m)
    (hSmall : torusMeshWidth b.side m ≤ K)
    (hWidth : torusMeshWidth b.side p ≤ (4 * (widthBase : ℝ)) * K)
    (C : Finset (Child p)) (hC : C.Nonempty) {fiber : ℕ} (sites : C × Fin fiber ↪ Child m)
    (hSites : Finset.univ.map sites = subperiodWitnessSites V hValid)
    (hHome : ∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val)
    {gain μ : ℝ} (hGain : gain ∈ Icc (0 : ℝ) 1) (hDensity : b.density ≤ 2)
    (j : Fin (b.particles + 1)) (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) v T) :
    let r := torusMeshWidth b.side m
    let S := subperiodWitnessSites V hValid
    let w := sparseProbeQuarterField b.side S gain
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    let E := staticFieldSectorExcess b v T w (-1) μ j
    0 ≤ E ∧ E / ((C.card : ℝ) * K) ≤
      (((2 * widthBase + 1 : ℕ) : ℝ) ^ 3 * (54 * (4 : ℝ) ^ ζ) / 32) * (r / K) ^ (1 - ζ) := by
  subst m
  exact warmQuarter_activeExcess_div_surface_le b v T hm hK V hV hValid hSmall hWidth C hC sites
    hSites hHome hGain hDensity j hZ hSupport

theorem excess_div_surface_le (hBase : 0 < base) (hK : 0 < K)
    (hWidth : s.mesh.fineSide ≤ K) (hGain : gain ∈ Icc (0 : ℝ) 1) (hDensity : b.density ≤ 2)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - s.sector.val) ≤
      canonicalFreeEnergy (b.withParticles s.sector) v T) :
    0 ≤ s.excess ∧ s.excess / ((s.coarse.card : ℝ) * K) ≤
      (((2 * (coarseFactor * base) + 1 : ℕ) : ℝ) ^ 3 * (54 * (4 : ℝ) ^ ζ) / 32) * (s.mesh.fineSide / K) ^ (1 - ζ) := by
  let n := base ^ s.mesh.coarseLevel
  let N := base ^ s.mesh.fineLevel
  have hMesh : s.mesh.siteCount = n * N := by
    change base ^ (s.mesh.fineLevel + s.mesh.coarseLevel) = base ^ s.mesh.coarseLevel * base ^ s.mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hR := RoundedCondensateMesh.torusMeshWidth_siteCount hBase s.mesh
  rw [← hR]
  exact activeExcess_div_surface_le_of_meshEq b v T hMesh (s.mesh.siteCount_pos hBase) hK s.witness
    s.balanced s.valid (hR.trans_le hWidth) s.coarseHi s.coarse s.nonempty s.sites s.sites_eq s.home
    hGain hDensity s.sector hZ hSupport s.active

end
end WarmSelectedQuarterFillingTest
end BoseEinstein
