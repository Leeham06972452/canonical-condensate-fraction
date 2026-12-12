import BoseEinstein.WarmQuarterOrderedReferenceCaps
import BoseEinstein.WarmQuarterOrderedFineCountsFromNativeExchange

/-! The native warm witnesses with the large coarse scale fixed before all limits. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness
open scoped Topology

noncomputable section

/-- The proof may choose a fixed integral multiple of the healing cutoff
for coarse rounding. The sparse growth cutoff stays at four healing lengths. -/
def EventuallyWarmRoundedWitnesses (coarseFactor : ℕ)
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (base : ℕ) (ζ : ℝ)
    (P : (b : Box) → Interaction → Temperature → ℝ → ℝ → {m : ℕ} → Finset (Child m) → Prop) : Prop :=
  ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
    let b := scaledBox (hρ i) box
    let w := v.densityDilation (hρ i)
    let τ := densityDilationTemperature (hρ i) (T i)
    let K := densityDilationHealingLength v (hρ i)
    let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
    ∀ mesh : RoundedCondensateMesh (base : ℝ) (4 * (coarseFactor : ℝ) * K) nominal b.side.val,
      let m := mesh.siteCount
      let r := torusMeshWidth b.side m
      let n := base ^ mesh.coarseLevel
      let N := base ^ mesh.fineLevel
      ∀ (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n N (4 * K / r) ζ V →
      ∀ hValid : ∀ x ∈ V, ∀ j, x j < m,
      P b w τ K μ (subperiodWitnessSites V hValid)

theorem EventuallyWarmRoundedWitnesses.mono
    {coarseFactor : ℕ} {v : Interaction} {ρ : ℕ → ℝ} {T : ℕ → Temperature} {hρ : ∀ i, 0 < ρ i}
    {base : ℕ} {ζ : ℝ}
    {P Q : (b : Box) → Interaction → Temperature → ℝ → ℝ → {m : ℕ} → Finset (Child m) → Prop}
    (h : EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ P)
    (hPQ : ∀ b w τ K μ {m} (S : Finset (Child m)), P b w τ K μ S → Q b w τ K μ S) :
    EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ Q := by
  unfold EventuallyWarmRoundedWitnesses at h ⊢
  filter_upwards [h] with nominal hNominal
  filter_upwards [hNominal] with i hi
  filter_upwards [hi] with box hBox
  intro b w τ K μ mesh m r n N V hV hValid
  exact hPQ b w τ K μ (subperiodWitnessSites V hValid) (hBox mesh V hV hValid)

/-- The common exchange assumption applies to the very same probes at
the selected coarse rounding. -/
theorem eventually_warmRoundedNativeAuxiliary_of_coarseExchange
    (coarseFactor : ℕ) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (base : ℕ) (ζ gain : ℝ) {D width : ℝ} (hWidth : 0 < width) (hWidth₁ : width ≤ 1)
    (h : EventuallyNativeCoarseExchange D v ρ T hρ) :
    EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (WarmRoundedQuarterNativeAuxiliary D width gain) := by
  unfold EventuallyWarmRoundedWitnesses
  apply Eventually.of_forall
  intro nominal
  filter_upwards [h hWidth hWidth₁] with i hi
  filter_upwards [hi] with box hBox
  intro b w τ K μ mesh m r n N V hV hValid
  exact (hBox.nativeFields gain (subperiodWitnessSites V hValid)).2

theorem RoundedCondensateMesh.selectedWarmCoarseWidth
    (L : SideLength) {base coarseFactor : ℕ} (hBase : 0 < base) {K nominal : ℝ}
    (mesh : RoundedCondensateMesh (base : ℝ) (4 * (coarseFactor : ℝ) * K) nominal L.val) :
    torusMeshWidth L (base ^ mesh.coarseLevel) ∈
      Ico (4 * (coarseFactor : ℝ) * K) (4 * ((coarseFactor * base : ℕ) : ℝ) * K) := by
  have hH : torusMeshWidth L (base ^ mesh.coarseLevel) = mesh.coarseSide := by
    change L.val / ((base ^ mesh.coarseLevel : ℕ) : ℝ) = mesh.coarseSide
    apply (div_eq_iff (by exact_mod_cast (pow_pos hBase mesh.coarseLevel).ne')).mpr
    rw [mul_comm, Nat.cast_pow]
    exact mesh.coarse_tiling
  rw [hH]
  constructor
  · exact mesh.coarseSide_mem.1
  · exact mesh.coarseSide_mem.2.trans_eq (by push_cast; ring)

/-- The selected layout covers the exact original fine-site set, using
the same quarter probes and without shifting their centers. -/
theorem exists_warmSelectedRoundedLayout
    (L : SideLength) {base coarseFactor : ℕ} (hBase : 0 < base) {K nominal : ℝ}
    (mesh : RoundedCondensateMesh (base : ℝ) (4 * (coarseFactor : ℝ) * K) nominal L.val)
    (V : Finset GoodSiteWitness.Position) {ζ : ℝ}
    (hV : BalancedPeriodicSites (base ^ mesh.coarseLevel) (base ^ mesh.fineLevel)
      (4 * K / torusMeshWidth L mesh.siteCount) ζ V)
    (hValid : ∀ x ∈ V, ∀ j, x j < mesh.siteCount) :
    ∃ (C : Finset (Child (base ^ mesh.coarseLevel))), C.Nonempty ∧ ∃ (fiber : ℕ)
      (sites : C × Fin fiber ↪ Child mesh.siteCount),
      Finset.univ.map sites = subperiodWitnessSites V hValid ∧
      (∀ i q, torusTrimmedMeshCell L (sites (i, q)) (3 / 8) ⊆ torusMeshCell L i.val) ∧
      Pairwise (fun i j : C ↦ 30 * torusMeshWidth L (base ^ mesh.coarseLevel) ≤
        torusDistance L (torusMeshCenter L i.val) (torusMeshCenter L j.val)) := by
  have hMesh : mesh.siteCount = base ^ mesh.coarseLevel * base ^ mesh.fineLevel := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  generalize hm : mesh.siteCount = m at hV hValid ⊢
  have hm' : m = base ^ mesh.coarseLevel * base ^ mesh.fineLevel := hm.symm.trans hMesh
  clear hm
  subst m
  exact exists_warmRoundedQuarterLongLayout L (pow_pos hBase _) (pow_pos hBase _) V hV hValid

end
end BoseEinstein
