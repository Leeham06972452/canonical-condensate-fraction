import BoseEinstein.CanonicalMarkedEndpointSeparation
import Mathlib.Algebra.Order.Floor.Div

/-! # Close-pair failure tails on periodic lists of mesh sites -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

private theorem exists_pairwise_avoiding_neighborhood (S : Finset ι) (N : ι → Finset ι) (d : ℕ)
    (hSelf : ∀ i, i ∈ N i) (hSymm : ∀ i j, j ∈ N i → i ∈ N j) (hCap : ∀ i, (N i).card ≤ d) :
    ∃ J ⊆ S, (↑J : Set ι).Pairwise (fun i j ↦ j ∉ N i) ∧ S.card ≤ d * J.card := by
  classical
  refine Finset.strongInductionOn S ?_
  · intro S ih
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi⟩ := hS
      let remainder := S \ N i
      have hi' : i ∉ remainder := fun hm ↦ (Finset.mem_sdiff.mp hm).2 (hSelf i)
      have hlt : remainder ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun hEq ↦ hi' (hEq ▸ hi)⟩
      obtain ⟨J, hJ, hSep, hCount⟩ := ih remainder hlt
      have hiJ : i ∉ J := fun hiJ ↦ hi' (hJ hiJ)
      refine ⟨insert i J, Finset.insert_subset_iff.mpr ⟨hi, hJ.trans Finset.sdiff_subset⟩, ?_, ?_⟩
      · intro j hj k hk hjk
        simp only [Finset.mem_coe, Finset.mem_insert] at hj hk
        obtain rfl | hj := hj
        · exact (Finset.mem_sdiff.mp (hJ (hk.resolve_left hjk.symm))).2
        obtain rfl | hk := hk
        · exact fun hNear ↦ (Finset.mem_sdiff.mp (hJ hj)).2 (hSymm _ _ hNear)
        exact hSep hj hk hjk
      · rw [Finset.card_insert_of_notMem hiJ, Nat.mul_succ]
        have hSum := Finset.card_sdiff_add_card_inter S (N i)
        have hIntersection : (S ∩ N i).card ≤ d :=
          (Finset.card_le_card Finset.inter_subset_right).trans (hCap i)
        change remainder.card + (S ∩ N i).card = S.card at hSum
        omega
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-- Select a separated sublist of mesh centers. The size loss is bounded
by the number of mesh cells in one periodic encounter neighborhood. -/
theorem exists_pairwise_torusMeshCenters_separated (L : SideLength) {m : ℕ} (hm : 0 < m)
    (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus L)
    (hHome : ∀ i ∈ S, center i ∈ torusMeshCell L i) (q : ℕ) {R : ℝ}
    (hRadius : 2 * R < (q : ℝ) * torusMeshWidth L m) :
    ∃ J ⊆ S, (↑J : Set (GoodSiteRouting.Child m)).Pairwise
      (fun i j ↦ 2 * R < torusDistance L (center i) (center j)) ∧ S.card ≤ (2 * q + 1) ^ 3 * J.card := by
  classical
  let N := fun i : GoodSiteRouting.Child m ↦ Finset.univ.filter (GoodSiteRouting.PeriodicNear q i)
  have hMem (i j : GoodSiteRouting.Child m) : j ∈ N i ↔ GoodSiteRouting.PeriodicNear q i j := by
    simp [N]
  have hSelf (i : GoodSiteRouting.Child m) : i ∈ N i := by
    exact (hMem i i).mpr (fun k ↦ Or.inl (by simp [Nat.dist]))
  have hSymm (i j : GoodSiteRouting.Child m) (h : j ∈ N i) : i ∈ N j :=
    (hMem j i).mpr ((hMem i j).mp h).symm
  have hCap (i : GoodSiteRouting.Child m) : (N i).card ≤ (2 * q + 1) ^ 3 := by
    rw [← Set.ncard_coe_finset]
    have hN : (↑(N i) : Set (GoodSiteRouting.Child m)) = {j | GoodSiteRouting.PeriodicNear q i j} := by
      ext j
      exact hMem i j
    rw [hN]
    exact GoodSiteRouting.periodicNear_card q i
  obtain ⟨J, hJ, hSep, hCount⟩ := exists_pairwise_avoiding_neighborhood S N _ hSelf hSymm hCap
  refine ⟨J, hJ, ?_, hCount⟩
  intro i hi j hj hij
  by_contra! hDistance
  have hNear := periodicNear_of_torusDistance_lt_meshWidth L hm q (hHome i (hJ hi)) (hHome j (hJ hj))
    (hDistance.trans_lt hRadius)
  exact hSep hi hj hij ((hMem i j).mpr hNear)

/-- Joint close-pair failures for an arbitrary list of periodic mesh cells.
The exponent accounts for the number of overlapping tested balls. -/
theorem exists_uniform_canonicalMarkedHardSphere_meshBallClosePairs_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D * b.volume → ∀ (α : Icc (0 : ℝ) 1) (u : Time)
      {m : ℕ}, (hm : 0 < m) → ∀ (S : Finset (GoodSiteRouting.Child m))
      (center : GoodSiteRouting.Child m → Torus b.side), (∀ i ∈ S, center i ∈ torusMeshCell b.side i) →
      ∀ (q : ℕ) {R s : ℝ}, 0 ≤ R → 0 ≤ s → 2 * R < (q : ℝ) * torusMeshWidth b.side m →
      ((ENNReal.ofReal C) ^ 2 * ENNReal.ofReal (4 * Real.pi * R ^ 3) * ENNReal.ofReal (4 * Real.pi * s ^ 3)) ≤ 1 →
      canonicalMarkedLoopMeasure b (.hardSphere a) T α
        {p | ∀ i ∈ S, canonicalPhaseClosePair b u (deletionTorusExclusionBall b.side (center i) R) s
          (canonicalMarkedFirstHalf b T p)} ≤
        ((ENNReal.ofReal C) ^ 2 * ENNReal.ofReal (4 * Real.pi * R ^ 3) * ENNReal.ofReal (4 * Real.pi * s ^ 3)) ^
          (S.card ⌈/⌉ (2 * q + 1) ^ 3) := by
  obtain ⟨C, hC, hBall⟩ := exists_uniform_canonicalMarkedHardSphere_ballClosePairs_le a T hD hDilute
  refine ⟨C, hC, fun b hSide hL hN α u m hm S center hHome q R s hR hs hRadius hSmall ↦ ?_⟩
  obtain ⟨J, hJ, hSep, hCount⟩ := exists_pairwise_torusMeshCenters_separated b.side hm S center hHome q hRadius
  have hSep' : Pairwise (fun i j : J ↦ 2 * R < torusDistance b.side (center i) (center j)) := by
    intro i j hij
    exact hSep i.property j.property (fun h ↦ hij (Subtype.ext h))
  let c := (ENNReal.ofReal C) ^ 2 * ENNReal.ofReal (4 * Real.pi * R ^ 3) * ENNReal.ofReal (4 * Real.pi * s ^ 3)
  let d := (2 * q + 1) ^ 3
  have hd : 0 < d := by dsimp [d]; positivity
  have hExponent : S.card ⌈/⌉ d ≤ J.card := (ceilDiv_le_iff_le_mul hd).mpr hCount
  calc
    _ ≤ canonicalMarkedLoopMeasure b (.hardSphere a) T α
      {p | ∀ i : J, canonicalPhaseClosePair b u (deletionTorusExclusionBall b.side (center i) R) s
        (canonicalMarkedFirstHalf b T p)} := by
      apply measure_mono
      intro p hp
      change ∀ i ∈ S, canonicalPhaseClosePair b u (deletionTorusExclusionBall b.side (center i) R) s
        (canonicalMarkedFirstHalf b T p) at hp
      exact fun i ↦ hp i (hJ i.property)
    _ ≤ c ^ J.card := by
      simpa only [Fintype.card_coe, Function.comp_apply, c] using
        hBall b hSide hL hN α u (center ∘ Subtype.val : J → Torus b.side) hR hs hSep'
    _ ≤ c ^ (S.card ⌈/⌉ d) := pow_le_pow_right_of_le_one' hSmall hExponent

end
end BoseEinstein
