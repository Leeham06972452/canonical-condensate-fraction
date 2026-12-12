import BoseEinstein.ExchangeCoarseUpperPhysicalGridGeometry
import BoseEinstein.ExchangeFillingUpperMixedGridReadout

/-! The sum of actual physical plateau counts over charts is the refined mesh count. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal BigOperators

noncomputable section

/-- The refined index with the indicated parent and child. -/
def exchangeUpperRefinedChild {m n : ℕ} (c : Child m) (j : Child n) : Child (m * n) :=
  fun z ↦ ⟨n * (c z).val + (j z).val, by
    calc
      n * (c z).val + (j z).val < n * (c z).val + n := Nat.add_lt_add_left (j z).isLt _
      _ = ((c z).val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (c z).isLt)⟩

@[simp] theorem shiftedMeshParent_exchangeUpperRefinedChild {m n : ℕ} (hn : 0 < n)
    (c : Child m) (j : Child n) : shiftedMeshParent hn (exchangeUpperRefinedChild c j) = c := by
  funext z
  apply Fin.ext
  change (n * (c z).val + (j z).val) / n = (c z).val
  rw [Nat.mul_add_div hn, Nat.div_eq_of_lt (j z).isLt, Nat.add_zero]

@[simp] theorem shiftedMeshChild_exchangeUpperRefinedChild {m n : ℕ} (hn : 0 < n)
    (c : Child m) (j : Child n) : shiftedMeshChild hn (exchangeUpperRefinedChild c j) = j := by
  funext z
  apply Fin.ext
  change (n * (c z).val + (j z).val) % n = (j z).val
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (j z).isLt]

/-- A refined mesh sum factors into the selected parents and all their children. -/
theorem sum_exchangeCoarseMeshRefinement_eq {A : Type*} [AddCommMonoid A] {m n : ℕ}
    (hn : 0 < n) (cells : Finset (Child m)) (f : Child (m * n) → A) :
    (∑ i ∈ exchangeCoarseMeshRefinement hn cells, f i) =
      ∑ c ∈ cells, ∑ j : Child n, f (exchangeUpperRefinedChild c j) := by
  rw [← Finset.sum_product cells Finset.univ (fun w ↦ f (exchangeUpperRefinedChild w.1 w.2))]
  symm
  refine Finset.sum_bij (fun w _ ↦ exchangeUpperRefinedChild w.1 w.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_product.mp hw).1⟩
  · intro w _ z _ h
    exact Prod.ext (by simpa using congrArg (shiftedMeshParent hn) h)
      (by simpa using congrArg (shiftedMeshChild hn) h)
  · intro i hi
    refine ⟨(shiftedMeshParent hn i, shiftedMeshChild hn i),
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_univ _⟩, ?_⟩
    apply shiftedMesh_parent_child_injective hn
    exact Prod.ext (by simp) (by simp)

private theorem localMultipleCount_ae_eq_of_ae_eq {b : Box} {Q R : Set (Torus b.side)}
    (hQR : Q =ᵐ[(volume : Measure (Torus b.side))] R) :
    (fun X : Configuration b ↦ localMultipleCount Q X) =ᵐ[volume]
      fun X ↦ localMultipleCount R X := by
  have h (i : Fin b.particles) : ∀ᵐ X : Configuration b ∂volume, X i ∈ Q ↔ X i ∈ R :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin b.particles ↦ (volume : Measure (Torus b.side))) i).ae
      (hQR.mono (fun _ h ↦ Iff.of_eq h))
  filter_upwards [ae_all_iff.mpr h] with X hX
  have hLabels : localCellLabels Q X = localCellLabels R X := by
    ext i
    simpa only [mem_localCellLabels] using hX i
  simp only [localMultipleCount, hLabels]

/-- On the actual physical configuration space, the sum over all selected
native charts and local child cells is the genuine refined mesh count. -/
theorem exchangeUpperPhysicalChart_sum_localMultipleCount_ae_eq
    (b : Box) {m n : ℕ} [NeZero m] (hn : 0 < n)
    {K : ℝ} (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hWidth : torusMeshWidth b.side m ≤ 2 * K)
    (cells : Finset (Child m)) :
    let d := torusMeshWidth b.side m
    let l := torusMeshWidth b.side (m * n)
    (fun X : Configuration b ↦ ∑ c ∈ cells, ∑ j ∈ localSubdivisionFinset n,
      (localMultipleCount (localExchangeLift b.side (exchangeUpperPhysicalChartCorner b.side K c) ⁻¹'
        exchangeUpperPlateauSubcell K d l j) X : ℝ)) =ᵐ[volume]
      fun X ↦ ∑ i ∈ exchangeCoarseMeshRefinement hn cells, (localMultipleCount (torusMeshCell b.side i) X : ℝ) := by
  intro d l
  have h (c : Child m) (j : Child n) :
      ∀ᵐ X : Configuration b ∂volume,
      localMultipleCount (localExchangeLift b.side (exchangeUpperPhysicalChartCorner b.side K c) ⁻¹'
        exchangeUpperPlateauSubcell K d l (localSubdivisionIndex n j)) X =
        localMultipleCount (torusMeshCell b.side (exchangeUpperRefinedChild c j)) X := by
    apply localMultipleCount_ae_eq_of_ae_eq
    simpa only [shiftedMeshParent_exchangeUpperRefinedChild, shiftedMeshChild_exchangeUpperRefinedChild] using
      exchangeUpperPhysicalChart_subcell_ae_eq b.side hn hK hL hWidth (exchangeUpperRefinedChild c j)
  filter_upwards [ae_all_iff.mpr (fun c ↦ ae_all_iff.mpr (h c))] with X hX
  rw [sum_exchangeCoarseMeshRefinement_eq hn cells]
  apply Finset.sum_congr rfl
  intro c _
  rw [localSubdivisionFinset, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  exact Nat.cast_inj.mpr (hX c j)

end
end BoseEinstein
