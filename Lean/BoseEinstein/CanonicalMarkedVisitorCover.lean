import BoseEinstein.CanonicalMarkedHalfPathExponential
import BoseEinstein.FreePathCoverEntropy

/-! # Free path covering bounds for periodic visitor incidences -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

/-- The set of tested site balls visited by a singleton half path. -/
def canonicalPathVisitedSites {L : SideLength} {m : ℕ} (S : Finset (GoodSiteRouting.Child m))
    (center : GoodSiteRouting.Child m → Torus L) (R : ℝ) (ω : ConfigurationPath 1 L) :
    Finset (GoodSiteRouting.Child m) :=
  S.filter (fun i ↦ pathVisitsBall L R (center i) 0 ω)

theorem measurable_card_canonicalPathVisitedSites {L : SideLength} {m : ℕ} (S : Finset (GoodSiteRouting.Child m))
    (center : GoodSiteRouting.Child m → Torus L) (R : ℝ) :
    Measurable (fun ω ↦ (canonicalPathVisitedSites S center R ω).card) := by
  simp only [canonicalPathVisitedSites, Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.ite
    (pathVisitsBall_isClosed L R (center i) (0 : Fin 1)).measurableSet measurable_const

/-- The three scaled free Wiener coordinates before torus projection. -/
def canonicalVisitorFreeIncrement (t : ℝ) (w : CoordinatePaths 1) : HalfIncrementPath :=
  fun j ↦ Real.sqrt (2 * t) • w (0, j)

theorem measurePreserving_canonicalVisitorFreeIncrement (t : ℝ) :
    MeasurePreserving (canonicalVisitorFreeIncrement t) (coordinateWiener 1) (freeHalfIncrementLaw t) := by
  let e := Equiv.uniqueProd (Fin 3) (Fin 1)
  let reindex := fun w : CoordinatePaths 1 ↦ fun j : Fin 3 ↦ w (0, j)
  let scale := fun w : HalfIncrementPath ↦ fun j ↦ Real.sqrt (2 * t) • w j
  have hScaleMap : Measurable (fun w : C(Time, ℝ) ↦ Real.sqrt (2 * t) • w) := by fun_prop
  have hScale : MeasurePreserving scale (Measure.pi fun _ : Fin 3 ↦ wiener) (freeHalfIncrementLaw t) := by
    refine ⟨Measurable.of_eval (fun j ↦ hScaleMap.comp (measurable_pi_apply j)), ?_⟩
    exact Measure.pi_map_pi (fun _ ↦ hScaleMap.aemeasurable)
  have hReindex : MeasurePreserving reindex (coordinateWiener 1) (Measure.pi fun _ : Fin 3 ↦ wiener) :=
    measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ wiener) e
  exact hScale.comp hReindex

private theorem torusDistance_freeTrajectory_le_three {L : SideLength} (t : ℝ) (w : CoordinatePaths 1)
    (X : Configuration ⟨1, L⟩) {u v : Time}
    (h : dist (incrementValue (canonicalVisitorFreeIncrement t w) u)
      (incrementValue (canonicalVisitorFreeIncrement t w) v) ≤ 1) :
    torusDistance L (freeTrajectory 1 L t w X u 0) (freeTrajectory 1 L t w X v 0) ≤ 3 := by
  have hπ := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mp h
  have hCoord (j : Fin 3) : dist (freeTrajectory 1 L t w X u 0 j) (freeTrajectory 1 L t w X v 0 j) ≤ 1 := by
    let x := Real.sqrt (2 * t) * w (0, j) u
    let y := Real.sqrt (2 * t) * w (0, j) v
    change dist (X 0 j + (x : AddCircle L.val)) (X 0 j + (y : AddCircle L.val)) ≤ 1
    rw [dist_add_left]
    have hReal : |x - y| ≤ 1 := by
      simpa only [incrementValue, canonicalVisitorFreeIncrement, ContinuousMap.smul_apply,
        smul_eq_mul, Real.dist_eq, x, y] using hπ j
    have hSq := addCircle_dist_coe_sq_le L x y
    have hd₀ : 0 ≤ dist (x : AddCircle L.val) (y : AddCircle L.val) := dist_nonneg
    nlinarith [sq_abs (x - y), hd₀, abs_nonneg (x - y)]
  change OAI.HardSphere.torusDistance L (freeTrajectory 1 L t w X u 0) (freeTrajectory 1 L t w X v 0) ≤ 3
  simpa only [mul_one] using FreeVisits.torusDistance_le_three_of_coord L _ _ (by norm_num : (0 : ℝ) ≤ 1) hCoord

private theorem card_meshCentersNear_le {L : SideLength} {m : ℕ} (hm : 0 < m)
    (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus L)
    (hHome : ∀ i ∈ S, center i ∈ torusMeshCell L i) (q : ℕ) {R : ℝ}
    (hRadius : 2 * R < (q : ℝ) * torusMeshWidth L m) (p : Torus L) :
    (S.filter (fun i ↦ torusDistance L p (center i) ≤ R)).card ≤ (2 * q + 1) ^ 3 := by
  let K := S.filter (fun i ↦ torusDistance L p (center i) ≤ R)
  by_cases hK : K.Nonempty
  · obtain ⟨i, hi⟩ := hK
    have hi' := Finset.mem_filter.mp hi
    have hSub : (↑K : Set (GoodSiteRouting.Child m)) ⊆ {j | GoodSiteRouting.PeriodicNear q i j} := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hTri := torusDistance_triangle L (center i) p (center j)
      rw [torusDistance_comm L (center i) p] at hTri
      apply periodicNear_of_torusDistance_lt_meshWidth L hm q (hHome i hi'.1) (hHome j hj'.1)
      linarith only [hTri, hi'.2, hj'.2, hRadius]
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hSub).trans (GoodSiteRouting.periodicNear_card q i)
  · rw [show (S.filter _).card = K.card from rfl, Finset.not_nonempty_iff_eq_empty.mp hK, Finset.card_empty]
    exact Nat.zero_le _

/-- A cover of the lifted Brownian path bounds the number of physical
site balls it can visit, including at the torus seam. -/
theorem card_canonicalPathVisitedSites_le_cover {L : SideLength} {m : ℕ} (hm : 0 < m)
    (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus L)
    (hHome : ∀ i ∈ S, center i ∈ torusMeshCell L i) (q : ℕ) {R : ℝ}
    (hRadius : 2 * (R + 3) < (q : ℝ) * torusMeshWidth L m)
    (t : ℝ) (w : CoordinatePaths 1) (X : Configuration ⟨1, L⟩) :
    (canonicalPathVisitedSites S center R (freeTrajectory 1 L t w X)).card ≤
      (2 * q + 1) ^ 3 * pathCoverCount 1 (by norm_num) (canonicalVisitorFreeIncrement t w) := by
  let K := pathCoverCount 1 (by norm_num) (canonicalVisitorFreeIncrement t w)
  obtain ⟨c, hc⟩ := pathCoverCount_spec (by norm_num : (0 : ℝ) < 1) (canonicalVisitorFreeIncrement t w)
  let B := fun j : Fin K ↦ S.filter (fun i ↦ torusDistance L (freeTrajectory 1 L t w X (c j) 0) (center i) ≤ R + 3)
  have hSub : canonicalPathVisitedSites S center R (freeTrajectory 1 L t w X) ⊆ Finset.univ.biUnion B := by
    intro i hi
    obtain ⟨hiS, u, hu⟩ := Finset.mem_filter.mp hi
    obtain ⟨j, hj⟩ := hc u
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hiS, ?_⟩⟩
    have hNear := torusDistance_freeTrajectory_le_three t w X hj
    have hTri := torusDistance_triangle L (freeTrajectory 1 L t w X (c j) 0)
      (freeTrajectory 1 L t w X u 0) (center i)
    rw [torusDistance_comm L (freeTrajectory 1 L t w X (c j) 0) (freeTrajectory 1 L t w X u 0)] at hTri
    have hu' : torusDistance L (freeTrajectory 1 L t w X u 0) (center i) ≤ R := hu
    linarith only [hTri, hNear, hu']
  calc
    _ ≤ (Finset.univ.biUnion B).card := Finset.card_le_card hSub
    _ ≤ ∑ j, (B j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin K, (2 * q + 1) ^ 3 := Finset.sum_le_sum fun j _ ↦
      card_meshCentersNear_le hm S center hHome q hRadius (freeTrajectory 1 L t w X (c j) 0)
    _ = _ := by simp [K, mul_comm]

end
end BoseEinstein
