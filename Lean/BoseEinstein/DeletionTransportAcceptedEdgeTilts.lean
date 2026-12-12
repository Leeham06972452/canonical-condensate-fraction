import BoseEinstein.DeletionTransportAcceptedTorusMixture

/-! # Edge target assignments for the actual accepted paths -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory

noncomputable section

variable {I X : Type*} [DecidableEq I]
variable {b j : ℕ} {Good : (i : ℕ) → Child (b ^ i) → Prop} {x y : ℕ → Child b}

/-- The ordered sites of the accepted path, with no repeated site. -/
def deletionAcceptedOrderedSites (p : GoodRoutePath Good x y j) :
    Fin (p.val.val.length + 1) ↪ Child (b ^ j) :=
  ⟨fun i ↦ p.val.val.getVert i, fun i i' h ↦ Fin.ext
    (p.val.property.getVert_injOn (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp i'.isLt) h)⟩

theorem deletionAcceptedOrderedSites_mem (p : GoodRoutePath Good x y j)
    (i : Fin (p.val.val.length + 1)) :
    deletionAcceptedOrderedSites p i ∈ p.val.val.support.toFinset :=
  List.mem_toFinset.mpr (p.val.val.getVert_mem_support i)

/-- A valid site-label assignment supplies distinct physical labels in
their route order. -/
def deletionAcceptedOrderedLabels (p : GoodRoutePath Good x y j) (a : Child (b ^ j) → I)
    (home : I → Child (b ^ j)) (hHome : ∀ t ∈ p.val.val.support.toFinset, home (a t) = t) :
    Fin (p.val.val.length + 1) ↪ I where
  toFun i := a (deletionAcceptedOrderedSites p i)
  inj' i i' h :=
    (deletionAcceptedOrderedSites p).injective
      ((hHome _ (deletionAcceptedOrderedSites_mem p i)).symm.trans
        ((congrArg home h).trans (hHome _ (deletionAcceptedOrderedSites_mem p i'))))

theorem deletionAcceptedOrderedLabels_range
    (p : GoodRoutePath Good x y j) (a : Child (b ^ j) → I) (home : I → Child (b ^ j))
    (hHome : ∀ t ∈ p.val.val.support.toFinset, home (a t) = t) :
    Finset.univ.map (deletionAcceptedOrderedLabels p a home hHome) =
      p.val.val.support.toFinset.image a := by
  ext i
  constructor
  · intro hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_image.mpr ⟨_, deletionAcceptedOrderedSites_mem p k, rfl⟩
  · intro hi
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp ht)
    exact Finset.mem_map.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, Finset.mem_univ _, rfl⟩

/-- The initial site for Change 1 is the first vertex. For Change 2 it is
the last vertex. Both are necessarily present in the accepted path. -/
theorem deletionAcceptedEndpoint_mem (p : GoodRoutePath Good x y j) (second : Bool) :
    (if second then ancestor y j else ancestor x j) ∈ p.val.val.support.toFinset := by
  cases second
  · exact List.mem_toFinset.mpr p.val.val.start_mem_support
  · exact List.mem_toFinset.mpr p.val.val.end_mem_support

omit [DecidableEq I] in
/-- Each adjacent pair of selected labels has neighboring physical homes. -/
theorem deletionAcceptedOrderedLabels_adj
    (p : GoodRoutePath Good x y j) (a : Child (b ^ j) → I) (home : I → Child (b ^ j))
    (hHome : ∀ t ∈ p.val.val.support.toFinset, home (a t) = t) (i : Fin p.val.val.length) :
    (periodicGrid (b ^ j)).Adj (home (deletionAcceptedOrderedLabels p a home hHome i.castSucc))
      (home (deletionAcceptedOrderedLabels p a home hHome i.succ)) := by
  change (periodicGrid (b ^ j)).Adj (home (a (deletionAcceptedOrderedSites p i.castSucc)))
    (home (a (deletionAcceptedOrderedSites p i.succ)))
  rw [hHome _ (deletionAcceptedOrderedSites_mem p i.castSucc),
    hHome _ (deletionAcceptedOrderedSites_mem p i.succ)]
  exact p.val.val.adj_getVert_succ i.isLt

/-- This is the exact unary update of Change 1 or Change 2 on the actual
ordered sites and sampled labels of a valid route. -/
def deletionAcceptedEdgeTilt (p : GoodRoutePath Good x y j) (a : Child (b ^ j) → I)
    (home : I → Child (b ^ j)) (second : Bool) (initial : I)
    (hValid : deletionValidSiteLabels p.val.val.support.toFinset
      (if second then ancestor y j else ancestor x j) initial home a)
    (f : I → X → ℝ) (target : Fin p.val.val.length → X → ℝ) : I → X → ℝ :=
  let mark := deletionAcceptedOrderedLabels p a home hValid.2
  if second then deletionRouteChange2 mark f target else deletionRouteChange1 mark f target

/-- All tilt conditions of the physical accepted-mixture theorem come
from the original unary bounds and the normalized targets on its edges. -/
theorem deletionAcceptedEdgeTilt_properties [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (p : GoodRoutePath Good x y j) (a : Child (b ^ j) → I)
    (home : I → Child (b ^ j)) (second : Bool) (initial : I)
    (hValid : deletionValidSiteLabels p.val.val.support.toFinset
      (if second then ancestor y j else ancestor x j) initial home a)
    (f : I → X → ℝ) (target : Fin p.val.val.length → X → ℝ) {M G : ℝ} (hG : 1 ≤ G)
    (hf : DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ f i))
    (ht : DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ target i))
    (hDom : ∀ e u, target e u ≤ G * f (a (deletionAcceptedOrderedSites p e.castSucc)) u ∧
      target e u ≤ G * f (a (deletionAcceptedOrderedSites p e.succ)) u) :
    let g := deletionAcceptedEdgeTilt p a home second initial hValid f target
    DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ g i) ∧
      (∀ i ∉ p.val.val.support.toFinset.image a, g i = f i) ∧ g initial = f initial ∧
      ∀ i u, g i u ≤ G * f i u := by
  let mark := deletionAcceptedOrderedLabels p a home hValid.2
  have hN := deletionRouteChanges_inherit mark f target
    (fun _ w ↦ Measurable w ∧ (∫ u, w u ∂μ) = 1 ∧ (∀ u, 0 ≤ w u) ∧ ∀ᵐ u ∂μ, w u ≤ M)
    (fun i ↦ ⟨hf.measurable i (), hf.normalized i (), hf.nonneg i (), hf.upper i ()⟩)
    (fun e ↦ ⟨ht.measurable e (), ht.normalized e (), ht.nonneg e (), ht.upper e ()⟩)
    (fun e ↦ ⟨ht.measurable e (), ht.normalized e (), ht.nonneg e (), ht.upper e ()⟩)
  have hBound (g : I → X → ℝ) (hg : ∀ i, Measurable (g i) ∧ (∫ u, g i u ∂μ) = 1 ∧
      (∀ u, 0 ≤ g i u) ∧ ∀ᵐ u ∂μ, g i u ≤ M) :
      DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ g i) :=
    ⟨fun i _ ↦ (hg i).1, fun i _ ↦ (hg i).2.1, fun i _ ↦ (hg i).2.2.1, fun i _ ↦ (hg i).2.2.2⟩
  have hOrder := deletionAcceptedOrderedLabels_range p a home hValid.2
  have hT := deletionRouteChanges_domination mark f target hG (fun i ↦ hf.nonneg i ()) hDom
  cases second
  · intro g
    change DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ deletionRouteChange1 mark f target i) ∧ _
    refine ⟨hBound _ hN.1, fun i hi ↦ deletionRouteChange1_eq_base_of_notMem mark f target (hOrder.symm ▸ hi), ?_, hT.1⟩
    have hi : mark 0 = initial := by
      change a (p.val.val.getVert 0) = initial
      rw [p.val.val.getVert_zero]
      exact hValid.1
    exact hi ▸ deletionRouteChange1_initial mark f target
  · intro g
    change DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ deletionRouteChange2 mark f target i) ∧ _
    refine ⟨hBound _ hN.2, fun i hi ↦ deletionRouteChange2_eq_base_of_notMem mark f target (hOrder.symm ▸ hi), ?_, hT.2⟩
    have hi : mark (Fin.last p.val.val.length) = initial := by
      change a (p.val.val.getVert p.val.val.length) = initial
      rw [p.val.val.getVert_length]
      exact hValid.1
    exact hi ▸ deletionRouteChange2_final mark f target

end
end BoseEinstein
