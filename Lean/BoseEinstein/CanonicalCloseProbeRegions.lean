import BoseEinstein.CanonicalCloseChildProbes
import BoseEinstein.SparseFieldTimeCut

/-! # Physical sparse probe regions and their cut occupancy -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open OAI.HardSphere
open scoped ENNReal Classical

noncomputable section

/-- The local index of a child after its parent index is removed. -/
def shiftedMeshChild {m n : ℕ} (hn : 0 < n) (i : Child (m * n)) : Child n :=
  fun k ↦ ⟨(i k).val % n, Nat.mod_lt _ hn⟩

theorem shiftedMesh_parent_child_injective {m n : ℕ} (hn : 0 < n) :
    Function.Injective (fun i : Child (m * n) ↦ (shiftedMeshParent hn i, shiftedMeshChild hn i)) := by
  intro i j h
  funext k
  apply Fin.ext
  have hp := congrArg (fun w : Child m × Child n ↦ (w.1 k).val) h
  have hc := congrArg (fun w : Child m × Child n ↦ (w.2 k).val) h
  change (i k).val / n = (j k).val / n at hp
  change (i k).val % n = (j k).val % n at hc
  rw [← Nat.mod_add_div (i k).val n, hp, hc, Nat.mod_add_div]

variable {G : Type*} [AddCommGroup G]

/-- Counted probes are the translated selected child cells in parent cells
that meet at least one test region. The parent set does not depend on the
sampled particle configuration. -/
def closeChildProbeRegion (L : SideLength) {m n k : ℕ} (hn : 0 < n)
    (index : Child n ≃ G) (shape : Finset G) (S : Finset (Child k)) (R : ℝ)
    (s : Fin 3 → Bool) (offset : Child m → G) : Set (Torus L) :=
  ⋃ i : Child (m * n), ⋃ (_ : ∃ site ∈ S,
      ((halfShiftedTorusParentCell L (n := n) s (shiftedMeshParent hn i)) ∩
          deletionTorusExclusionBall L (torusMeshCenter L site) R).Nonempty),
    ⋃ (_ : index (shiftedMeshChild hn i) ∈ translatedChildSubset shape (offset (shiftedMeshParent hn i))),
      halfShiftedTorusMeshCell L s i

theorem measurableSet_closeChildProbeRegion (L : SideLength) {m n k : ℕ} (hn : 0 < n)
    (index : Child n ≃ G) (shape : Finset G) (S : Finset (Child k)) (R : ℝ)
    (s : Fin 3 → Bool) (offset : Child m → G) :
    MeasurableSet (closeChildProbeRegion L hn index shape S R s offset) :=
  MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_halfShiftedTorusMeshCell L s i

/-- Each selected piece lies in a fixed enlargement of the tested
neighborhoods. This is independent of the selected offsets. -/
theorem closeChildProbeRegion_subset_enlarged_balls (L : SideLength) {m n k : ℕ}
    (hm : 0 < m) (hn : 0 < n) (index : Child n ≃ G) (shape : Finset G) (S : Finset (Child k)) (R : ℝ)
    (s : Fin 3 → Bool) (offset : Child m → G) :
    closeChildProbeRegion L hn index shape S R s offset ⊆
      ⋃ i ∈ S, deletionTorusExclusionBall L (torusMeshCenter L i) (R + 3 * torusMeshWidth L m) := by
  intro x hx
  simp only [closeChildProbeRegion, mem_iUnion] at hx
  obtain ⟨i, ⟨site, hSite, y, hyP, hyB⟩, _, hx⟩ := hx
  have hxP := halfShiftedTorusMeshCell_subset_parent L hn s i hx
  have hD := torusDistance_le_of_mem_halfShiftedTorusParentCell L hm s _ hyP hxP
  refine mem_iUnion.mpr ⟨site, mem_iUnion.mpr ⟨hSite, ?_⟩⟩
  exact (torusDistance_triangle L (torusMeshCenter L site) y x).trans (add_le_add hyB hD)

/-- Every offset outcome has the same upper bound on selected volume in
each parent. This is the sparsity bound used before the offset averaging. -/
theorem volume_closeChildProbeRegion_inter_parent_le (L : SideLength) {m n k : ℕ}
    (hm : 0 < m) (hn : 0 < n) (index : Child n ≃ G) (shape : Finset G) (S : Finset (Child k)) (R : ℝ)
    (s : Fin 3 → Bool) (offset : Child m → G) (parent : Child m) :
    (volume : Measure (Torus L)) (closeChildProbeRegion L hn index shape S R s offset ∩
      halfShiftedTorusParentCell L (n := n) s parent) ≤
      (shape.card : ℝ≥0∞) * ENNReal.ofReal (torusMeshWidth L (m * n) ^ 3) := by
  let selected := translatedChildSubset shape (offset parent)
  let C := (Finset.univ : Finset (Child (m * n))).filter (fun i ↦
    shiftedMeshParent hn i = parent ∧ index (shiftedMeshChild hn i) ∈ selected)
  have hCard : C.card ≤ shape.card := by
    rw [← card_translatedChildSubset shape (offset parent)]
    apply Finset.card_le_card_of_injOn (t := selected) (fun i ↦ index (shiftedMeshChild hn i))
    · exact fun i hi ↦ (Finset.mem_filter.mp hi).2.2
    · intro i hi j hj hEq
      exact shiftedMesh_parent_child_injective hn (Prod.ext
        ((Finset.mem_filter.mp hi).2.1.trans (Finset.mem_filter.mp hj).2.1.symm)
        (index.injective hEq))
  have hSub : closeChildProbeRegion L hn index shape S R s offset ∩
      halfShiftedTorusParentCell L (n := n) s parent ⊆ ⋃ i ∈ C, halfShiftedTorusMeshCell L s i := by
    rintro x ⟨hx, hParent⟩
    simp only [closeChildProbeRegion, mem_iUnion] at hx
    obtain ⟨i, _, hSelected, hi⟩ := hx
    have hParent' := halfShiftedTorusMeshCell_subset_parent L hn s i hi
    have hEq : shiftedMeshParent hn i = parent := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_halfShiftedTorusParentCell L (n := n) hm s hne)
        hParent' hParent
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq, ?_⟩, hi⟩⟩
    rw [hEq] at hSelected
    exact hSelected
  calc
    _ ≤ (volume : Measure (Torus L)) (⋃ i ∈ C, halfShiftedTorusMeshCell L s i) := measure_mono hSub
    _ ≤ ∑ i ∈ C, (volume : Measure (Torus L)) (halfShiftedTorusMeshCell L s i) :=
      measure_biUnion_finset_le C _
    _ ≤ _ := by
      simp only [volume_halfShiftedTorusMeshCell L (Nat.mul_pos hm hn), Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul' (Nat.cast_le.mpr hCard) le_rfl

/-- The volume fraction bound agrees with the probability of selecting a
particular child. -/
theorem volume_closeChildProbeRegion_inter_parent_le_fraction [Fintype G]
    (L : SideLength) {m n k : ℕ} (hm : 0 < m) (hn : 0 < n)
    (index : Child n ≃ G) (shape : Finset G) (S : Finset (Child k)) (R : ℝ)
    (s : Fin 3 → Bool) (offset : Child m → G) (parent : Child m) :
    (volume : Measure (Torus L)) (closeChildProbeRegion L hn index shape S R s offset ∩
      halfShiftedTorusParentCell L (n := n) s parent) ≤
      ((shape.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) * ENNReal.ofReal (torusMeshWidth L m ^ 3) := by
  have hCard : Fintype.card G = n ^ 3 := by simpa using (Fintype.card_congr index).symm
  have hWidth : torusMeshWidth L (m * n) = torusMeshWidth L m / (n : ℝ) := by
    rw [torusMeshWidth, torusMeshWidth, Nat.cast_mul, div_div]
  refine (volume_closeChildProbeRegion_inter_parent_le L hm hn index shape S R s offset parent).trans_eq ?_
  rw [hWidth, div_pow, ENNReal.ofReal_div_of_pos (show 0 < (n : ℝ) ^ 3 from by positivity),
    ← Nat.cast_pow, ENNReal.ofReal_natCast, hCard, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ac_rfl

private theorem cutProbeCount_eq_card (b : Box) (A : Set (Torus b.side)) (x : Configuration b) :
    cutProbeCount b A x = ((Finset.univ.filter fun i ↦ x i ∈ A).card : ℝ) := by
  rw [cutProbeCount, cutFieldSum, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i ∈ A <;> simp [hi]

/-- Two distinct labels from each witnessed parent enter the probe
whenever every witnessed child is selected. Disjoint parent cells keep
all selected labels distinct across sites. -/
theorem two_mul_card_le_closeChildProbeCount (b : Box) {m n k : ℕ} (hm : 0 < m) (hn : 0 < n)
    (index : Child n ≃ G) (shape : Finset G) (S J : Finset (Child k)) (hJS : J ⊆ S) (R : ℝ)
    (s : Fin 3 → Bool) (offset : Child m → G) (x : Configuration b)
    (child : J → Child (m * n)) (hInj : Function.Injective (shiftedMeshParent hn ∘ child))
    (left right : J → Fin b.particles) (hWitness : ∀ i, left i ≠ right i ∧
      x (left i) ∈ deletionTorusExclusionBall b.side (torusMeshCenter b.side i.val) R ∧
      x (left i) ∈ halfShiftedTorusMeshCell b.side s (child i) ∧ x (right i) ∈ halfShiftedTorusMeshCell b.side s (child i))
    (hSelected : ∀ i, index (shiftedMeshChild hn (child i)) ∈
      translatedChildSubset shape (offset (shiftedMeshParent hn (child i)))) :
    (2 * J.card : ℝ) ≤ cutProbeCount b (closeChildProbeRegion b.side hn index shape S R s offset) x := by
  let label (i : J × Fin 2) := if i.2 = 0 then left i.1 else right i.1
  have hCell (i : J × Fin 2) : x (label i) ∈ halfShiftedTorusMeshCell b.side s (child i.1) := by
    rcases i with ⟨j, d⟩
    fin_cases d
    · exact (hWitness j).2.2.1
    · exact (hWitness j).2.2.2
  have hLabel : Function.Injective label := by
    rintro ⟨i, d⟩ ⟨j, e⟩ h
    have hij : i = j := by
      by_contra hne
      have hDist := pairwise_disjoint_halfShiftedTorusParentCell b.side (n := n) hm s
        (fun he ↦ hne (hInj he))
      have hx := halfShiftedTorusMeshCell_subset_parent b.side hn s (child i) (hCell (i, d))
      have hy := halfShiftedTorusMeshCell_subset_parent b.side hn s (child j) (hCell (j, e))
      exact Set.disjoint_left.mp hDist hx (h.symm ▸ hy)
    subst j
    congr 1
    fin_cases d <;> fin_cases e
    · rfl
    · exact ((hWitness i).1 h).elim
    · exact ((hWitness i).1 h.symm).elim
    · rfl
  have hSelectedLabel (i : J × Fin 2) :
      x (label i) ∈ closeChildProbeRegion b.side hn index shape S R s offset := by
    have hParent : ∃ site ∈ S, ((halfShiftedTorusParentCell b.side (n := n) s (shiftedMeshParent hn (child i.1))) ∩
          deletionTorusExclusionBall b.side (torusMeshCenter b.side site) R).Nonempty :=
      ⟨i.1.val, hJS i.1.property, x (left i.1),
        halfShiftedTorusMeshCell_subset_parent b.side hn s (child i.1) (hWitness i.1).2.2.1, (hWitness i.1).2.1⟩
    simp only [closeChildProbeRegion, mem_iUnion]
    exact ⟨child i.1, hParent, hSelected i.1, hCell i⟩
  let e : (J × Fin 2) ↪ Fin b.particles := ⟨label, hLabel⟩
  have hSub : Finset.univ.map e ⊆ Finset.univ.filter (fun i ↦
      x i ∈ closeChildProbeRegion b.side hn index shape S R s offset) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSelectedLabel j⟩
  have hCount := Finset.card_le_card hSub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    mul_comm J.card 2] at hCount
  rw [cutProbeCount_eq_card]
  exact_mod_cast hCount

end
end BoseEinstein
