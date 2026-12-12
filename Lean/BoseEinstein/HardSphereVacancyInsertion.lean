import BoseEinstein.CycleInsertionContact
import BoseEinstein.SingletonInteraction
import BoseEinstein.SingletonPermutation

/-!
# A vacant site and an isolated singleton in the hard-sphere path law

At any given center, a bath avoiding the closed ball of radius twice the
hard-core radius can be paired with a singleton confined to the open
quarter-radius ball. The exact weight at each inherited permutation
factors into the vacant bath and the confined free singleton.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal

noncomputable section

theorem torusDistance_triangle (L : SideLength) (x y z : Torus L) :
    torusDistance L x z ≤ torusDistance L x y + torusDistance L y z := by
  let a : Position := WithLp.toLp 2 fun j ↦ dist (x j) (y j)
  let b : Position := WithLp.toLp 2 fun j ↦ dist (y j) (z j)
  let c : Position := WithLp.toLp 2 fun j ↦ dist (x j) (z j)
  have hdist (u v : Torus L) : ‖(WithLp.toLp 2 (fun j ↦ dist (u j) (v j)) : Position)‖ =
      torusDistance L u v := by
    rw [EuclideanSpace.norm_eq, torusDistance]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change ‖dist (u j) (v j)‖ ^ 2 = dist (u j) (v j) ^ 2
    rw [Real.norm_of_nonneg dist_nonneg]
  have hab : ‖c‖ ≤ ‖a + b‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro j _
    change ‖dist (x j) (z j)‖ ^ 2 ≤ ‖dist (x j) (y j) + dist (y j) (z j)‖ ^ 2
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) _
  exact (hdist x z).symm.trans_le ((hab.trans (norm_add_le a b)).trans_eq
    (congrArg₂ (· + ·) (hdist x y) (hdist y z)))

private def configurationPositionsIn (b : Box) (D : Set (Torus b.side)) : Set (Configuration b) :=
  {p | ∀ i, p i ∈ D}

private theorem isOpen_configurationPositionsIn (b : Box) {D : Set (Torus b.side)} (hD : IsOpen D) :
    IsOpen (configurationPositionsIn b D) := by
  rw [show configurationPositionsIn b D = ⋂ i : Fin b.particles, (fun p : Configuration b ↦ p i) ⁻¹' D from
    Set.ext fun p ↦ by simp only [configurationPositionsIn, mem_ofPred_eq, mem_iInter, mem_preimage]]
  exact isOpen_iInter_of_finite fun i ↦ hD.preimage (continuous_apply i)

/-- All positions of every trajectory lie in the prescribed region. -/
def pathsPositionsIn (b : Box) (D : Set (Torus b.side)) :
    Set (ConfigurationPath b.particles b.side) :=
  {p | range p ⊆ configurationPositionsIn b D}

theorem measurableSet_pathsPositionsIn (b : Box) {D : Set (Torus b.side)} (hD : IsOpen D) :
    MeasurableSet (pathsPositionsIn b D) :=
  (ContinuousMap.isOpen_setOfPred_range_subset (isOpen_configurationPositionsIn b hD)).measurableSet

/-- All particle paths avoid the closed ball about `z` throughout the period. -/
def vacantSiteEvent (b : Box) (t R : ℝ) (z : Torus b.side) : Set (CanonicalLoopSample b) :=
  let A := pathsPositionsIn b {x | R < torusDistance b.side x z}
  ((fun p ↦ (singletonBathBranches b t p).1) ⁻¹' A) ∩ ((fun p ↦ (singletonBathBranches b t p).2) ⁻¹' A)

/-- The whole singleton path lies in the open ball about `z`. -/
def confinedSingletonEvent (b : Box) (t r : ℝ) (z : Torus b.side) : Set (LoopPathSample (b.withParticles 1)) :=
  let A := pathsPositionsIn (b.withParticles 1) {x | torusDistance b.side x z < r}
  ((fun p ↦ (singletonInsertedBranches b t p).1) ⁻¹' A) ∩
    ((fun p ↦ (singletonInsertedBranches b t p).2) ⁻¹' A)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
theorem continuous_torusDistance_right (L : SideLength) (z : Torus L) :
    Continuous (fun x : Torus L ↦ torusDistance L x z) := by
  have hPair : Continuous (fun x : Torus L ↦ (x, z)) := continuous_id.prodMk continuous_const
  have h := (BoseEinstein.continuous_torusDistance L).comp hPair
  simpa only [Function.comp_def] using h

theorem measurableSet_vacantSiteEvent (b : Box) (t R : ℝ) (z : Torus b.side) :
    MeasurableSet (vacantSiteEvent b t R z) := by
  have hD : IsOpen {x : Torus b.side | R < torusDistance b.side x z} :=
    isOpen_lt continuous_const (continuous_torusDistance_right b.side z)
  have hA := measurableSet_pathsPositionsIn b hD
  have hB := measurable_singletonBathBranches b t
  exact (hB.fst hA).inter (hB.snd hA)

theorem measurableSet_confinedSingletonEvent (b : Box) (t r : ℝ) (z : Torus b.side) :
    MeasurableSet (confinedSingletonEvent b t r z) := by
  have hD : IsOpen {x : Torus b.side | torusDistance b.side x z < r} :=
    isOpen_lt (continuous_torusDistance_right b.side z) continuous_const
  have hA := measurableSet_pathsPositionsIn (b.withParticles 1) hD
  have hB := measurable_singletonInsertedBranches b t
  exact (hB.fst hA).inter (hB.snd hA)

set_option maxHeartbeats 550000 in
theorem vacantSiteEvent_prod_confinedSingletonEvent_subset_separated (b : Box)
    (a : {a : ℝ // 0 < a}) (t : ℝ) (m : ℕ) (z : Torus b.side) :
    (vacantSiteEvent (b.withParticles m) t (2 * a.val) z ×ˢ confinedSingletonEvent b t (a.val / 4) z) ⊆
      separatedBathAndCycle b (.hardSphere a) t m 1 := by
  let A := b.withParticles m
  let B := b.withParticles 1
  intro q hq
  have hDisjoint (x y : Torus b.side) (hx : 2 * a.val < torusDistance b.side x z)
      (hy : torusDistance b.side y z < a.val / 4) :
      a.val < torusDistance b.side x y := by
    linarith [torusDistance_triangle b.side x y z, a.property]
  have hB₁ (u : Time) (i : Fin m) :
      2 * a.val < torusDistance b.side ((singletonBathBranches A t q.1).1 u i) z :=
    hq.1.1 (mem_range_self u) i
  have hB₂ (u : Time) (i : Fin m) :
      2 * a.val < torusDistance b.side ((singletonBathBranches A t q.1).2 u i) z :=
    hq.1.2 (mem_range_self u) i
  have hS₁ (u : Time) (i : Fin 1) :
      torusDistance b.side ((singletonInsertedBranches b t q.2).1 u i) z < a.val / 4 :=
    hq.2.1 (mem_range_self u) i
  have hS₂ (u : Time) (i : Fin 1) :
      torusDistance b.side ((singletonInsertedBranches b t q.2).2 u i) z < a.val / 4 :=
    hq.2.2 (mem_range_self u) i
  constructor
  · intro u i j
    refine ⟨hDisjoint _ _ (hB₁ u i) (hS₁ u j), ?_⟩
    have hEnd : relabelConfiguration B (finRotate 1) q.2.1.2 = q.2.1.2 := by
      rw [finRotate_one]
      rfl
    change a.val < torusDistance b.side ((singletonBathBranches A t q.1).2 u i)
      (loopBranchPath B t (q.2.1.1, relabelConfiguration B (finRotate 1) q.2.1.2) q.2.2.2 u j)
    rw [hEnd]
    exact hDisjoint _ _ (hB₂ u i) (hS₂ u j)
  · intro u i j hij
    exact (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The joint mass of any measurable test on the vacant bath and a
confined singleton factors at every inherited permutation and marked label. -/
theorem hardSphere_vacancy_fixedPermutation_mass_on (b : Box) (a : {a : ℝ // 0 < a})
    (t : ℝ) (m : ℕ) (z : Torus b.side) (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    {H : Set (CanonicalLoopSample (b.withParticles m))} (hH : MeasurableSet H)
    (hHU : H ⊆ vacantSiteEvent (b.withParticles m) t (2 * a.val) z) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let E := splitLoopPathSample B (singletonLabelSplit i)
    let U := (fun p : LoopPathSample A ↦ (τ, p)) ⁻¹' H
    let V := confinedSingletonEvent b t (a.val / 4) z
    fixedPermutationLoopMeasure B (.hardSphere a) t (adjoinSingletonPermutation i τ) (E ⁻¹' (U ×ˢ V)) =
      fixedPermutationLoopMeasure A (.hardSphere a) t τ U *
        freeSingletonLoopMeasure b t V := by
  intro A B E U V
  let e := singletonLabelSplit i
  let σ := adjoinSingletonPermutation i τ
  have hU : MeasurableSet U := (measurable_const.prodMk measurable_id) hH
  have hV : MeasurableSet V := measurableSet_confinedSingletonEvent b t (a.val / 4) z
  have hS : MeasurableSet (E ⁻¹' (U ×ˢ V)) := E.measurable (hU.prod hV)
  have hb (j : Fin m) : σ (e (.inl j)) = e (.inl (τ j)) := adjoinSingletonPermutation_bath i τ j
  have hc (j : Fin 1) : σ (e (.inr j)) = e (.inr (finRotate 1 j)) := by
    simp only [σ, e, singletonLabelSplit_inr, adjoinSingletonPermutation_fixed]
  have hSep : E ⁻¹' (U ×ˢ V) ⊆ separatedLoopInsertion B (.hardSphere a) t σ (bathLabelEmbedding e) := by
    intro p hp
    have hQ : ((τ, (E p).1), (E p).2) ∈ separatedBathAndCycle B (.hardSphere a) t m 1 :=
      vacantSiteEvent_prod_confinedSingletonEvent_subset_separated B a t m z ⟨hHU hp.1, hp.2⟩
    have h := (mem_separatedBathAndCycle_iff_separatedLoopInsertion B (.hardSphere a) t e σ τ hb hc
      (E p).1 (E p).2).mp hQ
    change E.symm (E p) ∈ _ at h
    rwa [E.symm_apply_apply] at h
  have hEq := prod_freePermutationLoopMeasure_apply_eq_of_separated B (.hardSphere a) t e σ τ
    (finRotate 1) hb hc hS hSep
  have hInv : E.symm ⁻¹' (E ⁻¹' (U ×ˢ V)) = U ×ˢ V := by
    ext p
    simp only [mem_preimage, E.apply_symm_apply]
  change ((fixedPermutationLoopMeasure A (.hardSphere a) t τ).prod
      (freePermutationLoopMeasure (b.withParticles 1) t (finRotate 1))) (E.symm ⁻¹' (E ⁻¹' (U ×ˢ V))) = _ at hEq
  let _ := sfinite_loopPathReference (b.withParticles 1)
  let _ : SFinite (freePermutationLoopMeasure (b.withParticles 1) t (finRotate 1)) := by
    unfold freePermutationLoopMeasure
    infer_instance
  rw [hInv, Measure.prod_prod, finRotate_one] at hEq
  exact hEq.symm

/-- The fixed-permutation factorization on the whole vacant bath event. -/
theorem hardSphere_vacancy_fixedPermutation_mass (b : Box) (a : {a : ℝ // 0 < a})
    (t : ℝ) (m : ℕ) (z : Torus b.side) (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let E := splitLoopPathSample B (singletonLabelSplit i)
    let U := (fun p : LoopPathSample A ↦ (τ, p)) ⁻¹' vacantSiteEvent A t (2 * a.val) z
    let V := confinedSingletonEvent b t (a.val / 4) z
    fixedPermutationLoopMeasure B (.hardSphere a) t (adjoinSingletonPermutation i τ) (E ⁻¹' (U ×ˢ V)) =
      fixedPermutationLoopMeasure A (.hardSphere a) t τ U * freeSingletonLoopMeasure b t V :=
  hardSphere_vacancy_fixedPermutation_mass_on b a t m z i τ
    (measurableSet_vacantSiteEvent (b.withParticles m) t (2 * a.val) z) subset_rfl

end
end BoseEinstein
