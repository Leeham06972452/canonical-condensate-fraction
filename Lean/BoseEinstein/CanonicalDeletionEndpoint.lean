import BoseEinstein.CanonicalDeletionEndpointMeasure
import BoseEinstein.FineSiteEndpointAverage

/-!
# From terminal deletion densities to the physical condensate density

The terminal rectangle bounds combine over distinct sites, giving the exact
fraction of retained endpoint pairs in the uniform torus measure.
-/

namespace BoseEinstein

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

/-- A uniform physical open-kernel lower bound on different-site terminal
pairs yields the condensate density bound with the exact retained fraction. -/
theorem canonicalCondensateDensity_ge_of_terminalKernel {J : Type*} [Fintype J]
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (root : Fin b.particles) {m : ℕ} (hm : 0 < m)
    {w c : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1 / 2) (hc : 0 ≤ c)
    (I : (Fin 3 → Fin m) → J → Set (Torus b.side))
    (hI : ∀ i j, MeasurableSet (I i j))
    (hDisjoint : ∀ i, Pairwise (Disjoint on I i))
    (hCover : ∀ i, (⋃ j, I i j) = torusTrimmedMeshCell b.side i w) :
    let μ := uniformInsertedRoot b.side
    let K (p : Torus b.side × Torus b.side) := canonicalOpenCycleKernel b v T p.1 p.2
    (∀ i j, i ≠ j → ∀ k l, ENNReal.ofReal c * (μ (I i k) * μ (I j l)) ≤
      ∫⁻ p in I i k ×ˢ I j l, K p ∂μ.prod μ) →
    c * ((1 - 2 * w) ^ 6 * (1 - 1 / (m : ℝ) ^ 3)) ≤
      condensateDensity (canonicalOccupationLaw v) b T := by
  classical
  intro μ K hLower
  let Q (i : Fin 3 → Fin m) := torusTrimmedMeshCell b.side i w
  let r := 1 - 2 * w
  have hr : 0 ≤ r := by dsimp only [r]; linarith
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hCard : 0 < Fintype.card (Fin 3 → Fin m) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using pow_pos hm 3
  have hMass (i : Fin 3 → Fin m) : (μ (Q i)).toReal = r ^ 3 / (Fintype.card (Fin 3 → Fin m) : ℝ) := by
    change (uniformInsertedRoot b.side (torusTrimmedMeshCell b.side i w)).toReal = _
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [uniformInsertedRoot_torusTrimmedMeshCell b.side hm i hw hw₁,
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hr _) (pow_nonneg hm₀.le _))]
  have hSite (i j : Fin 3 → Fin m) (hij : i ≠ j) :
      ENNReal.ofReal c * (μ (Q i) * μ (Q j)) ≤ ∫⁻ p in Q i ×ˢ Q j, K p ∂μ.prod μ := by
    change ENNReal.ofReal c * (μ (torusTrimmedMeshCell b.side i w) *
      μ (torusTrimmedMeshCell b.side j w)) ≤
        ∫⁻ p in torusTrimmedMeshCell b.side i w ×ˢ torusTrimmedMeshCell b.side j w, K p ∂μ.prod μ
    rw [← hCover i, ← hCover j]
    exact kernelMass_ge_of_terminalPartition μ μ K _ (I i) (I j) (hI i) (hI j)
      (hDisjoint i) (hDisjoint j) (hLower i j hij)
  have hK : Measurable K := (Finset.measurable_fun_sum _ (fun i _ ↦
    Finset.measurable_fun_sum _ (fun σ _ ↦ measurable_openRootDensity b v (T.val⁻¹ / 2) i σ))).const_mul _
  have h := crossSiteKernel_lintegral_ge_of_equalSiteMass μ Q
    (fun i ↦ measurableSet_torusTrimmedMeshCell b.side i w)
    (pairwise_disjoint_torusTrimmedMeshCell b.side hm hw) K hc hCard hMass hSite
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_mul, Nat.reduceMul] at h
  rw [lintegral_prod _ hK.aemeasurable] at h
  change ENNReal.ofReal (c * (r ^ 6 * (1 - 1 / (m : ℝ) ^ 3))) ≤ openCycleEndpointAverage b v T at h
  rw [← ofReal_canonicalCondensateDensity_eq_openCycleEndpointAverage b v T hZ root] at h
  exact (ENNReal.ofReal_le_ofReal_iff (condensateDensity_nonneg _ _ _)).mp h

end
end BoseEinstein
