import BoseEinstein.SparseProbeWarmDirectBathBins

/-! Exact coverage of rejected direct proposals by their canonical bath contacts. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Set MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private SparseWarmPiece sparseWarmPieceSlot sparseWarmDirectNoise from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

private theorem measurePreserving_sparseWarmDirectNoise (a : Fin 2) :
    MeasurePreserving (fun β ↦ sparseWarmDirectNoise β a) (Bridge.law.prod Bridge.law) Bridge.law := by
  fin_cases a
  · exact measurePreserving_fst
  · exact measurePreserving_snd

/-- Exact identification of the rejecting old paths, including the
exclusion of all modified slots. -/
theorem sparseWholePeriodDirectBathBad_iff_exists_contact [Subsingleton s.Active] (root : s.Active)
    (T : Temperature) (old : CanonicalLoopSample b)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
    (hOld : ξ = (s.pathRecords (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T)
      (Equiv.refl _) old.1 old.2).2).2)
    (x : Torus b.side) (y : Fin 2 → Point) (β : Bridge.Noise × Bridge.Noise) (R : ℝ) {m : ℕ} (hm : 0 < m) :
    s.sparseWholePeriodDirectSample root z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β) ∈ s.sparseWholePeriodBathBad R ↔
      ∃ a : SparseWarmPiece s, ∃ j : Fin m, ∃ i : Fin b.particles,
        let phase := (sparseWarmPieceSlot s root a).1
        (phase, i) ∈ s.Exterior ∧
        (s.sparseWholePeriodDirectBathBinPath root z y a j (sparseWarmDirectNoise β a.1),
          sparseProbeBathBin b T (!phase) (sparseProbePhaseMeshTime m j.castSucc)
            (sparseProbePhaseMeshBathSuffix j) i old) ∈ sparseProbeBinContact b.side R := by
  rw [s.sparseWholePeriodBathBad_iff_exists_bin root T old _ hOld R hm]
  constructor
  · rintro ⟨a, e, he, j, q, hq⟩
    refine ⟨a, j, e.val.2, ?_, q, ?_⟩
    · rw [he, Prod.eta]
      exact e.property
    · rw [← s.sparseWholePeriodDirectSampleBathBin_read root z ξ x y β a j q]
      simpa only [he] using hq
  · rintro ⟨a, j, i, hi, q, hq⟩
    let e : s.Exterior := ⟨((sparseWarmPieceSlot s root a).1, i), hi⟩
    refine ⟨a, e, rfl, j, q, ?_⟩
    rw [s.sparseWholePeriodDirectSampleBathBin_read root z ξ x y β a j q]
    exact hq

set_option maxHeartbeats 1000000 in
/-- The complete bath failure mass for one old closed sample and one
root position is bounded by the finite sum of microscopic bin contacts. -/
theorem sparseWholePeriodDirectBathBad_le_binContactSum [Subsingleton s.Active] (root : s.Active)
    (T : Temperature) (old : CanonicalLoopSample b)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
    (hOld : ξ = (s.pathRecords (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T)
      (Equiv.refl _) old.1 old.2).2).2)
    (x : Torus b.side) (y : Fin 2 → Point) (R : ℝ) {m : ℕ} (hm : 0 < m) :
    (Bridge.law.prod Bridge.law) {β | s.sparseWholePeriodDirectSample root z ξ
      (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β) ∈ s.sparseWholePeriodBathBad R} ≤
      ∑ a : SparseWarmPiece s, ∑ j : Fin m, ∫⁻ γ, ∑ i : Fin b.particles,
        (sparseProbeBinContact b.side R).indicator 1
          (γ, sparseProbeBathBin b T (!(sparseWarmPieceSlot s root a).1) (sparseProbePhaseMeshTime m j.castSucc)
            (sparseProbePhaseMeshBathSuffix j) i old)
        ∂Bridge.law.map (s.sparseWholePeriodDirectBathBinPath root z y a j) := by
  let μ := Bridge.law.prod Bridge.law
  let P := s.sparseWholePeriodDirectBathBinPath root z y
  let Q (a : SparseWarmPiece s) (j : Fin m) (i : Fin b.particles) :=
    sparseProbeBathBin b T (!(sparseWarmPieceSlot s root a).1) (sparseProbePhaseMeshTime m j.castSucc)
      (sparseProbePhaseMeshBathSuffix j) i old
  let C := sparseProbeBinContact b.side R
  let A (a : SparseWarmPiece s) (j : Fin m) (i : Fin b.particles) := {γ | (γ, Q a j i) ∈ C}
  let F (a : SparseWarmPiece s) (j : Fin m) := (P a j) ∘ (fun β ↦ sparseWarmDirectNoise β a.1)
  have hA (a : SparseWarmPiece s) (j : Fin m) (i : Fin b.particles) : MeasurableSet (A a j i) :=
    (measurableSet_sparseProbeBinContact b.side R).preimage (measurable_id.prodMk measurable_const)
  have hMap (a : SparseWarmPiece s) (j : Fin m) :
      MeasurePreserving (F a j) μ (Bridge.law.map (P a j)) := by
    have hP : MeasurePreserving (P a j) Bridge.law (Bridge.law.map (P a j)) :=
      ⟨s.measurable_sparseWholePeriodDirectBathBinPath root z y a j, rfl⟩
    exact hP.comp (measurePreserving_sparseWarmDirectNoise a.1)
  have hSub : {β | s.sparseWholePeriodDirectSample root z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β) ∈
      s.sparseWholePeriodBathBad R} ⊆ ⋃ a, ⋃ j, ⋃ i, (F a j) ⁻¹' (A a j i) := by
    intro β hβ
    obtain ⟨a, j, i, _, hHit⟩ :=
      (s.sparseWholePeriodDirectBathBad_iff_exists_contact root T old z ξ hOld x y β R hm).mp hβ
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, hHit⟩⟩⟩
  refine (measure_mono hSub).trans ?_
  calc
    _ ≤ ∑ a, ∑ j, ∑ i, μ ((F a j) ⁻¹' (A a j i)) := (measure_iUnion_fintype_le μ _).trans <|
      Finset.sum_le_sum fun a _ ↦ (measure_iUnion_fintype_le μ _).trans <|
        Finset.sum_le_sum fun j _ ↦ measure_iUnion_fintype_le μ _
    _ = ∑ a, ∑ j, ∑ i, (Bridge.law.map (P a j)) (A a j i) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      exact (hMap a j).measure_preimage (hA a j i).nullMeasurableSet
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      let G (i : Fin b.particles) := (A a j i).indicator (fun _ ↦ (1 : ℝ≥0∞))
      have hG (i : Fin b.particles) : Measurable (G i) := measurable_const.indicator (hA a j i)
      change _ = ∫⁻ γ, ∑ i, G i γ ∂Bridge.law.map (P a j)
      rw [lintegral_finsetSum _ (fun i _ ↦ hG i)]
      exact Finset.sum_congr rfl fun i _ ↦ (lintegral_indicator_one (hA a j i)).symm

end
end BoseEinstein.OpenArmWholePeriodStitch
