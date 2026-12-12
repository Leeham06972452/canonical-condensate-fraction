import BoseEinstein.Model
import BoseEinstein.PathCovering

/-!
# Volume swept out along a lifted path

Projecting a covering ball in lifted coordinates to the torus is
nonexpansive in each coordinate. Adding the interaction radius gives
a cover by cubes, whose Haar volumes are uniformly bounded.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- A lifted increment path projected to the spatial torus. -/
def torusIncrementPath (L : SideLength) (X : Torus L) (ω : Fin 3 → C(Time, ℝ)) (u : Time) : Torus L :=
  fun j ↦ X j + (ω j u : AddCircle L.val)

theorem continuous_torusIncrementPath (L : SideLength) (X : Torus L) :
    Continuous (fun p : (Fin 3 → C(Time, ℝ)) × Time ↦ torusIncrementPath L X p.1 p.2) := by
  unfold torusIncrementPath
  fun_prop

def sweptTorusNeighborhood (L : SideLength) (R : ℝ) (X : Torus L) (ω : Fin 3 → C(Time, ℝ)) :
    Set (Torus L) :=
  {x | ∃ u : Time, torusDistance L x (torusIncrementPath L X ω u) ≤ R}

set_option maxHeartbeats 600000 in
theorem sweptTorusNeighborhood_joint_isClosed (L : SideLength) (R : ℝ) (X : Torus L) :
    IsClosed {p : (Fin 3 → C(Time, ℝ)) × Torus L | p.2 ∈ sweptTorusNeighborhood L R X p.1} := by
  let F := ((Fin 3 → C(Time, ℝ)) × Torus L) × Time
  have hP : Continuous (fun p : F ↦ torusIncrementPath L X p.1.1 p.2) :=
    (continuous_torusIncrementPath L X).comp (continuous_fst.fst.prodMk continuous_snd)
  have hQ : Continuous (fun p : F ↦ p.1.2) := continuous_fst.snd
  have hD : Continuous (fun p : F ↦ torusDistance L p.1.2 (torusIncrementPath L X p.1.1 p.2)) := by
    unfold torusDistance
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ (fun j _ ↦ ?_))
    have hq : Continuous (fun p : F ↦ p.1.2 j) := (continuous_apply j).comp hQ
    have hp : Continuous (fun p : F ↦ torusIncrementPath L X p.1.1 p.2 j) := (continuous_apply j).comp hP
    exact (hq.dist hp).pow 2
  have h := isClosedMap_fst_of_compactSpace
    {p : F | torusDistance L p.1.2 (torusIncrementPath L X p.1.1 p.2) ≤ R}
    (isClosed_le hD continuous_const)
  convert h using 1
  ext p
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨(p, u), hu, rfl⟩
  · rintro ⟨⟨q, u⟩, hu, rfl⟩
    exact ⟨u, hu⟩

theorem measurable_volume_sweptTorusNeighborhood (L : SideLength) (R : ℝ) (X : Torus L) :
    Measurable (fun ω ↦ volume (sweptTorusNeighborhood L R X ω)) :=
  measurable_measure_prodMk_left (sweptTorusNeighborhood_joint_isClosed L R X).measurableSet

private theorem torusDistance_coord_le (L : SideLength) (x y : Torus L) (j : Fin 3) :
    dist (x j) (y j) ≤ torusDistance L x y := by
  unfold torusDistance
  calc
    _ = Real.sqrt (dist (x j) (y j)^2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum
      (fun k _ ↦ sq_nonneg (dist (x k) (y k))) (Finset.mem_univ j))

private theorem dist_torusIncrementPath_coord_le (L : SideLength) (X : Torus L)
    (ω : Fin 3 → C(Time, ℝ)) (u v : Time) (j : Fin 3) :
    dist (torusIncrementPath L X ω u j) (torusIncrementPath L X ω v j) ≤ dist (ω j u) (ω j v) := by
  unfold torusIncrementPath
  have he : dist (X j + (ω j u : AddCircle L.val)) (X j + (ω j v : AddCircle L.val)) =
      dist (ω j u : AddCircle L.val) (ω j v : AddCircle L.val) := by
    simp only [dist_eq_norm]
    congr 1
    abel
  rw [he, dist_eq_norm, ← QuotientAddGroup.mk_sub, dist_eq_norm]
  exact QuotientAddGroup.norm_mk_le_norm

private theorem torus_volume_closedBall_le (L : SideLength) (r : ℝ) (hr : 0 ≤ r) (X : Torus L) :
    volume (Metric.closedBall X r) ≤ ENNReal.ofReal ((2*r)^3) := by
  rw [volume_pi_closedBall X hr, ENNReal.ofReal_pow (by positivity)]
  have h (j : Fin 3) : volume (Metric.closedBall (X j) r) ≤ ENNReal.ofReal (2*r) := by
    rw [AddCircle.volume_closedBall]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  calc
    _ ≤ ∏ _ : Fin 3, ENNReal.ofReal (2*r) := Finset.prod_le_prod (fun _ _ ↦ h _)
    _ = _ := by simp

/-- The swept volume is at most one cube of side \(4R\) for each ball of
the minimal lifted path cover at radius \(R\). -/
theorem volume_sweptTorusNeighborhood_le (L : SideLength) {R : ℝ} (hR : 0 < R) (X : Torus L)
    (ω : Fin 3 → C(Time, ℝ)) :
    volume (sweptTorusNeighborhood L R X ω) ≤
      ENNReal.ofReal ((4*R)^3) * (pathCoverCount R hR ω : ℝ≥0∞) := by
  obtain ⟨c, hc⟩ := pathCoverCount_spec hR ω
  let n := pathCoverCount R hR ω
  let U (i : Fin n) := Metric.closedBall (torusIncrementPath L X ω (c i)) (2*R)
  have hSub : sweptTorusNeighborhood L R X ω ⊆ ⋃ i : Fin n, U i := by
    rintro x ⟨u, hu⟩
    obtain ⟨i, hi⟩ := hc u
    refine mem_iUnion.mpr ⟨i, (dist_pi_le_iff (by positivity)).mpr (fun j ↦ ?_)⟩
    have h₁ := (torusDistance_coord_le L x (torusIncrementPath L X ω u) j).trans hu
    have h₂ := (dist_torusIncrementPath_coord_le L X ω u (c i) j).trans
      ((dist_pi_le_iff hR.le).mp hi j)
    calc
      _ ≤ dist (x j) (torusIncrementPath L X ω u j) +
        dist (torusIncrementPath L X ω u j) (torusIncrementPath L X ω (c i) j) := dist_triangle _ _ _
      _ ≤ R+R := add_le_add h₁ h₂
      _ = _ := by ring
  calc
    _ ≤ volume (⋃ i : Fin n, U i) := measure_mono hSub
    _ ≤ ∑' i : Fin n, volume (U i) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin n, ENNReal.ofReal ((4*R)^3) :=
      ENNReal.tsum_le_tsum (fun i ↦ by
        simpa only [show 2 * (2*R) = 4*R by ring] using
          torus_volume_closedBall_le L (2*R) (by positivity) (torusIncrementPath L X ω (c i)))
    _ = _ := by simp [tsum_fintype, n, mul_comm]

end
end BoseEinstein
