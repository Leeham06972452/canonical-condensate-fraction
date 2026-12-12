import BoseEinstein.WarmQuarterBalancedBathLayout
import BoseEinstein.SparseProbeWarmRelativeRetainedSupply

/-! Read the actual rounded witness as a balanced embedding of fine
quarter probes with exact subset relations to their coarse homes. -/

namespace BoseEinstein

open Set MeasureTheory GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Classical ENNReal

open private sparseMeshCenter_mem from BoseEinstein.SparseFieldTorusSmoothingMesh
open private torusTrimmedMeshInterval torusMeshInterval from BoseEinstein.TorusUniformMesh

noncomputable section

/-- The exact balanced periodic witness provides the embedding, its
complete fine-site set, the physical home containment, and separation. -/
theorem exists_warmRoundedQuarterLongLayout (L : SideLength) {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (V : Finset GoodSiteWitness.Position) {R ζ : ℝ} (hV : BalancedPeriodicSites n N R ζ V)
    (hValid : ∀ x ∈ V, ∀ j, x j < n * N) :
    ∃ C : Finset (Child n), C.Nonempty ∧ ∃ fiber : ℕ, ∃ sites : C × Fin fiber ↪ Child (n * N),
      Finset.univ.map sites = subperiodWitnessSites V hValid ∧
      (∀ i q, torusTrimmedMeshCell L (sites (i, q)) (3 / 8) ⊆ torusMeshCell L i.val) ∧
      Pairwise (fun i j : C ↦ 30 * torusMeshWidth L n ≤ torusDistance L (torusMeshCenter L i.val) (torusMeshCenter L j.val)) := by
  obtain ⟨C, hC, fiber, e, hSep, hParent, _⟩ := exists_warmQuarterBalancedBathLayout L hn hN V hV hValid
  let f : C × Fin fiber ≃ subperiodWitnessSites V hValid := (Equiv.prodComm _ _).trans e
  let sites := f.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨C, hC, fiber, sites, ?_, ?_, hSep⟩
  · ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (f i).property, fun hj ↦ ⟨f.symm ⟨j, hj⟩, congrArg Subtype.val (f.apply_symm_apply _)⟩⟩
  · intro i q
    let j := sites (i, q)
    have hCenter : torusMeshCenter L j ∈ torusMeshCell L i.val := hParent q i
    have hChild : torusMeshCenter L j ∈ torusTrimmedMeshCell L j 0 := by
      rw [show torusTrimmedMeshCell L j 0 = torusMeshCell L j from by
        ext x; simp [torusTrimmedMeshCell, torusMeshCell, torusTrimmedMeshInterval, torusMeshInterval]]
      exact sparseMeshCenter_mem L (Nat.mul_pos hn hN) j
    have hHome : shiftedMeshParent hN j = i.val := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_torusMeshCell L hn hne)
        (sparseProbeCore_subset_coarseCell L hn hN j le_rfl hChild) hCenter
    exact hHome ▸ sparseProbeCore_subset_coarseCell L hn hN j (by norm_num : (0 : ℝ) ≤ 3 / 8)

end
end BoseEinstein
