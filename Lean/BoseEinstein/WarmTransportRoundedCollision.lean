import BoseEinstein.WarmTransportAcceptedRouteCollision
import BoseEinstein.DeletionTransportSubperiodRouteEnvironmentLaw
import BoseEinstein.GoodSiteRouteEnvironmentMoment
import BoseEinstein.CanonicalDeletionTerminalCube
import BoseEinstein.MarkedSegmentCutBuffers

/-! # Physical terminal hits and retained-home collisions on the rounded mesh -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory Set MarkedSegment
open scoped Classical ENNReal

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

/-- The contribution of one eligible label to a terminal hit in the
conditional closed law. A non-home label contributes zero. -/
def warmRouteTerminalHitWeight (μ : Measure (I → X)) (S : Finset I) (U : Set X) (i : I) : ℝ :=
  if i ∈ S then μ.real {u | u i ∈ U} else 0

omit [Fintype I] in
theorem warmRouteTerminalHitWeight_nonneg (μ : Measure (I → X)) (S : Finset I) (U : Set X) (i : I) :
    0 ≤ warmRouteTerminalHitWeight μ S U i := by
  unfold warmRouteTerminalHitWeight
  split <;> positivity

omit [Fintype I] in
theorem warmRouteTerminalHitWeight_le_one (μ : Measure (I → X)) [IsProbabilityMeasure μ]
    (S : Finset I) (U : Set X) (i : I) : warmRouteTerminalHitWeight μ S U i ≤ 1 := by
  unfold warmRouteTerminalHitWeight
  split
  · exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  · exact zero_le_one

/-- The terminal physical label is sampled by the Gibbs hit mass of its
terminal cube, summed only over the labels in its home. -/
def warmRouteTerminalHitPMF (μ : Measure (I → X)) (S : Finset I) (U : Set X)
    (hMass : 0 < ∑ i, warmRouteTerminalHitWeight μ S U i) : PMF I :=
  PMF.ofFinset (fun i ↦ ENNReal.ofReal (warmRouteTerminalHitWeight μ S U i /
      ∑ j, warmRouteTerminalHitWeight μ S U j)) Finset.univ
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
        div_nonneg (warmRouteTerminalHitWeight_nonneg μ S U i) hMass.le),
      ← Finset.sum_div, div_self hMass.ne', ENNReal.ofReal_one])
    (fun i hi ↦ (hi (Finset.mem_univ i)).elim)

theorem support_warmRouteTerminalHitPMF_subset (μ : Measure (I → X)) (S : Finset I) (U : Set X)
    (hMass : 0 < ∑ i, warmRouteTerminalHitWeight μ S U i) :
    (warmRouteTerminalHitPMF μ S U hMass).support ⊆ (S : Set I) := by
  intro i hi
  by_contra hn
  have hz : i ∉ S := hn
  exact (PMF.mem_support_iff _ _).mp hi (by simp [warmRouteTerminalHitPMF, warmRouteTerminalHitWeight, hz])

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem warmRouteTerminalHitPMF_real_singleton (μ : Measure (I → X)) (S : Finset I) (U : Set X)
    (hMass : 0 < ∑ i, warmRouteTerminalHitWeight μ S U i) (i : I) :
    (warmRouteTerminalHitPMF μ S U hMass).toMeasure.real {i} =
      warmRouteTerminalHitWeight μ S U i / ∑ j, warmRouteTerminalHitWeight μ S U j := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  exact ENNReal.toReal_ofReal (div_nonneg (warmRouteTerminalHitWeight_nonneg μ S U i) hMass.le)

theorem roundedCondensateMesh_torusMeshWidth {base : ℕ} (hb : 0 < base)
    (L : SideLength) {H rNom : ℝ} (mesh : RoundedCondensateMesh (base : ℝ) H rNom L.val) :
    torusMeshWidth L (base ^ (mesh.fineLevel + mesh.coarseLevel)) = mesh.fineSide := by
  have hPower : 0 < (base : ℝ) ^ (mesh.fineLevel + mesh.coarseLevel) := pow_pos (Nat.cast_pos.mpr hb) _
  rw [torusMeshWidth, Nat.cast_pow]
  apply (div_eq_iff hPower.ne').2
  exact mesh.tiling.trans (mul_comm _ _)

/-- On the rounded fine mesh, two independent accepted paths with a
common terminal label collide elsewhere with probability bounded by a
constant times the inverse nominal fine side. The unconditioned terminal
uses its true conditional Gibbs hit weights, and each interior draw is
uniform among the retained labels in its physical home. -/
theorem warmRoundedAcceptedRouteLabelCollision_le
    {base level : ℕ} (hb : 4 ≤ base) (hb30 : 30 < base)
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {κ : ℝ} (hκ : 0 < κ)
    (hSmall : κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹)
    (L : SideLength) {H rNom : ℝ} (mesh : RoundedCondensateMesh (base : ℝ) H rNom L.val)
    (hDepth : mesh.fineLevel + mesh.coarseLevel = level + 1) (hrNom : 0 < rNom)
    {η β βMin t₀ a δ γ : ℝ} (hη : 0 < η) (hβMin : 0 < βMin) (hβ : βMin ≤ β)
    (ht₀ : 0 < t₀) (ha : 0 < a) (hδ : 0 < δ) (hγ : 0 < γ) (hTime : β ≤ t₀ * mesh.fineSide ^ 2)
    (x y : ℕ → Child base) (hDistinct : ancestor x (level + 1) ≠ ancestor y (level + 1))
    (anchor : I → Torus L) (μ : Measure (I → Torus L)) [IsProbabilityMeasure μ]
    (U : Bool → Set (Torus L)) (hVol : ∀ z, γ * mesh.fineSide ^ 3 ≤ (volume : Measure (Torus L)).real (U z))
    (hinge : Bool) (root : I) :
    let depth := level + 1
    let J := Child (base ^ depth)
    let site := fun two : Bool ↦ if two then ancestor y depth else ancestor x depth
    let home := fun i ↦ torusRouteHome L (pow_pos (by omega : 0 < base) depth) (anchor i)
    let eligible := fun j : J ↦ (Finset.univ : Finset I).filter (fun i ↦ home i = j)
    let r := mesh.fineSide
    let α := η / (halfPieces ⌊t₀ * r ^ 2 / β⌋₊ : ℝ)
    let leaf := fun j (w : Child (base ^ j)) ↦ ∃ h : j = depth,
      ((eligible ((Equiv.cast (congrArg (fun n ↦ Child (base ^ n)) h)) w)).card : ℝ) < a * α * r ^ 3 / 2
    let Good := recursivelyGood depth leaf
    let O := routeObstacle Good
    let c := η * βMin / (3 * t₀)
    let W := fun two ↦ ∑ i, warmRouteTerminalHitWeight μ (eligible (site two)) (U two) i
    let C := max (2 / (a * c)) (2 / (δ * (γ * c)))
    home root = site hinge →
    (∀ two, δ / 2 * (α * (volume : Measure (Torus L)).real (U two)) ≤ W two) →
    ∀ (hAccept : Accepted depth Good O x y),
    torusMeshWidth L (base ^ depth) = r ∧ ∃ endpoint : Bool → PMF I,
      (∀ two i, (endpoint two).toMeasure.real {i} = warmRouteTerminalHitWeight μ (eligible (site two)) (U two) i / W two) ∧
      let draw := fun j ↦ if j = site hinge then PMF.pure root
        else deletionStratumSitePMF (site false) (site true) endpoint eligible j
      let P := GoodRoutePath Good x y depth
      let sites := fun p : P ↦ p.val.val.support.toFinset
      let w := acceptedRouteMass hb hAccept
        (fun i _ ↦ routeObstacle_safe_child (recursivelyGood_near leaf) i) depth
      let ρ := Measure.pi fun j ↦ (draw j).toMeasure.prod (draw j).toMeasure
      (∀ p, site hinge ∈ sites p) ∧ draw (site hinge) = PMF.pure root ∧
      (∀ p j, j ∈ sites p → ∀ i ∈ (draw j).support, home i = j) ∧
      (∀ p j, j ∈ (sites p).erase (site hinge) → ∀ i, (draw j).toMeasure.real {i} ≤ C / rNom) ∧
      (∑ p, ∑ p', (w p * w p') * ρ.real (warmRouteLabelCollision (sites p) (sites p') (site hinge))) ≤
        (C / rNom) / κ * Real.exp ((54 * (10233 * (base : ℝ)) /
          (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) * (κ * (379 * (base : ℝ) * 61 ^ 3))) := by
  intro depth J site home eligible r α leaf Good O c W C hRoot hMass hAccept
  have hr : rNom ≤ r := mesh.fineSide_mem.1
  have hr₀ := hrNom.trans_le hr
  have hc : 0 < c := by dsimp [c]; positivity
  have hScale : c * r ≤ α * r ^ 3 :=
    deletionMarkingScale_wholePeriod hη hβMin hβ ht₀ hr₀ hTime
  have hα : 0 < α := div_pos hη (by unfold halfPieces; positivity)
  have hW (two : Bool) : (δ / 2) * (γ * c * r) ≤ W two := by
    apply le_trans _ (hMass two)
    apply mul_le_mul_of_nonneg_left _ (half_pos hδ).le
    calc
      γ * c * r = γ * (c * r) := by ring
      _ ≤ γ * (α * r ^ 3) := mul_le_mul_of_nonneg_left hScale hγ.le
      _ = α * (γ * r ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hVol two) hα.le
  have hW₀ (two : Bool) : 0 < W two := (by positivity : 0 < (δ / 2) * (γ * c * r)).trans_le (hW two)
  let endpoint := fun two ↦ warmRouteTerminalHitPMF μ (eligible (site two)) (U two) (hW₀ two)
  have hEq (two : Bool) (i : I) := warmRouteTerminalHitPMF_real_singleton μ (eligible (site two))
    (U two) (hW₀ two) i
  have hMesh : torusMeshWidth L (base ^ (level + 1)) = r := by
    simpa only [hDepth] using roundedCondensateMesh_torusMeshWidth (by omega : 0 < base) L mesh
  refine ⟨hMesh, endpoint, hEq, ?_⟩
  let draw := fun j ↦ if j = site hinge then PMF.pure root
    else deletionStratumSitePMF (site false) (site true) endpoint eligible j
  let q := C / rNom
  have hC₀ : 0 ≤ C := by dsimp [C]; positivity
  have hq : 0 ≤ q := div_nonneg hC₀ hrNom.le
  have hEndHome : ∀ two i, i ∈ (endpoint two).support → home i = site two := fun two i hi ↦
    (Finset.mem_filter.mp (support_warmRouteTerminalHitPMF_subset μ (eligible (site two))
      (U two) (hW₀ two) hi)).2
  have hEndAtom : ∀ two i, (endpoint two).toMeasure.real {i} ≤ q := by
    intro two i
    change (endpoint two).toMeasure.real {i} ≤ C / rNom
    rw [hEq]
    calc
      _ ≤ 1 / W two := div_le_div_of_nonneg_right (warmRouteTerminalHitWeight_le_one μ _ _ i) (hW₀ two).le
      _ ≤ 1 / ((δ / 2) * (γ * c * r)) := one_div_le_one_div_of_le (by positivity) (hW two)
      _ = (2 / (δ * (γ * c))) / r := by field_simp
      _ ≤ C / r := div_le_div_of_nonneg_right (le_max_right _ _) hr₀.le
      _ ≤ _ := div_le_div_of_nonneg_left hC₀ hrNom hr
  have hDraw (p : GoodRoutePath Good x y depth) :=
    deletionStratumSitePMF_properties (site false) (site true) hDistinct endpoint eligible home
      p.val.val.support.toFinset hq (hEndHome false) (hEndHome true) hEndAtom (by
        intro j hj _ _
        have hGood := p.property j (List.mem_toFinset.mp hj)
        have hSupply : a * α * r ^ 3 / 2 ≤ (eligible j).card := le_of_not_gt fun h ↦
          ((recursivelyGood_at_depth depth leaf j).mp hGood) ⟨rfl, h⟩
        refine ⟨Finset.card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < a * α * r ^ 3 / 2).trans_le hSupply)),
          fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩
        exact (deletionInteriorLabelProbability_le (eligible j) ha hr₀ hc hScale hSupply).trans
          ((div_le_div_of_nonneg_right (le_max_left _ _) hr₀.le).trans
            (div_le_div_of_nonneg_left hC₀ hrNom hr)))
  have hVisit (p : GoodRoutePath Good x y depth) : site hinge ∈ p.val.val.support.toFinset := by
    cases hinge
    · exact List.mem_toFinset.mpr p.val.val.start_mem_support
    · exact List.mem_toFinset.mpr p.val.val.end_mem_support
  have hHome (p : GoodRoutePath Good x y depth) (j : J) (hj : j ∈ p.val.val.support.toFinset)
      (i : I) (hi : i ∈ (draw j).support) : home i = j := by
    by_cases he : j = site hinge
    · have hi' : i = root := by simpa [draw, he] using hi
      exact hi' ▸ hRoot.trans he.symm
    · exact (hDraw p).2.2.1 j hj i (by simpa [draw, he] using hi)
  have hAtom (p : GoodRoutePath Good x y depth) (j : J)
      (hj : j ∈ p.val.val.support.toFinset.erase (site hinge)) (i : I) :
      (draw j).toMeasure.real {i} ≤ q := by
    have h := Finset.mem_erase.mp hj
    simpa [draw, h.1] using (hDraw p).2.2.2 j h.2 i
  refine ⟨hVisit, by simp, hHome, hAtom, ?_⟩
  exact warmAcceptedRouteLabelCollision_real_le hb (Nat.lt_succ_self level) hb30 hAccept
    (fun i _ ↦ routeObstacle_safe_child (recursivelyGood_near leaf) i) hContract hκ hSmall (site hinge) home draw hq
    hVisit hHome hAtom

end
end BoseEinstein
