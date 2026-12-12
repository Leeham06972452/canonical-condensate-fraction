import BoseEinstein.ConfinementGeometry
import OAI.Analysis.HardSphere.Geometry.ConfigurationPath

/-!
# Spatial dilation of canonical configuration paths
-/

namespace BoseEinstein

open Set
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

/-- The torus period after multiplying spatial coordinates by `s`. -/
def canonicalDilationSide (L s : SideLength) : SideLength :=
  ⟨s.val * L.val, mul_pos s.property L.property⟩

abbrev canonicalDilationBox (b : Box) (s : SideLength) : Box :=
  ⟨b.particles, canonicalDilationSide b.side s⟩

def canonicalDilationCircle (L s : SideLength) (x : AddCircle L.val) :
    AddCircle (canonicalDilationSide L s).val :=
  (s.val * liftedCoordinate L x : ℝ)

@[simp] theorem canonicalDilationCircle_coe (L s : SideLength) (x : ℝ) :
    canonicalDilationCircle L s (x : AddCircle L.val) =
      ((s.val * x : ℝ) : AddCircle (canonicalDilationSide L s).val) := by
  have hZero : ((liftedCoordinate L (x : AddCircle L.val) - x : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, project_liftedCoordinate, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hZero
  obtain ⟨m, hm⟩ := hZero
  apply sub_eq_zero.mp
  rw [canonicalDilationCircle, ← AddCircle.coe_sub, ← mul_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨m, ?_⟩
  simpa only [canonicalDilationSide, zsmul_eq_mul, mul_left_comm s.val (m : ℝ)] using
    congrArg (fun r : ℝ ↦ s.val * r) hm

theorem canonicalDilationCircle_add (L s : SideLength) (x y : AddCircle L.val) :
    canonicalDilationCircle L s (x + y) = canonicalDilationCircle L s x + canonicalDilationCircle L s y := by
  rw [← project_liftedCoordinate L x, ← project_liftedCoordinate L y]
  rw [← AddCircle.coe_add, canonicalDilationCircle_coe, mul_add, AddCircle.coe_add,
    canonicalDilationCircle_coe, canonicalDilationCircle_coe]

theorem canonicalDilationCircle_sub (L s : SideLength) (x y : AddCircle L.val) :
    canonicalDilationCircle L s (x - y) = canonicalDilationCircle L s x - canonicalDilationCircle L s y := by
  rw [← project_liftedCoordinate L x, ← project_liftedCoordinate L y]
  rw [← AddCircle.coe_sub, canonicalDilationCircle_coe, mul_sub, AddCircle.coe_sub,
    canonicalDilationCircle_coe, canonicalDilationCircle_coe]

theorem liftedCoordinate_canonicalDilationCircle (L s : SideLength) (x : AddCircle L.val) :
    liftedCoordinate (canonicalDilationSide L s) (canonicalDilationCircle L s x) =
      s.val * liftedCoordinate L x := by
  apply liftedCoordinate_project_of_mem_Ico
  exact ⟨mul_nonneg s.property.le (liftedCoordinate_mem_Ico L x).1,
    mul_lt_mul_of_pos_left (liftedCoordinate_mem_Ico L x).2 s.property⟩

theorem dist_canonicalDilationCircle (L s : SideLength) (x y : AddCircle L.val) :
    dist (canonicalDilationCircle L s x) (canonicalDilationCircle L s y) = s.val * dist x y := by
  let z := liftedCoordinate L (x - y)
  have hz : (z : AddCircle L.val) = x - y := project_liftedCoordinate L (x - y)
  calc
    _ = ‖canonicalDilationCircle L s (x - y)‖ := by rw [dist_eq_norm, canonicalDilationCircle_sub]
    _ = |s.val| * ‖(z : AddCircle L.val)‖ := AddCircle.norm_coe_mul L.val z s.val
    _ = _ := by rw [abs_of_pos s.property, hz, dist_eq_norm]

theorem continuous_canonicalDilationCircle (L s : SideLength) : Continuous (canonicalDilationCircle L s) := by
  have h : LipschitzWith ⟨s.val, s.property.le⟩ (canonicalDilationCircle L s) :=
    LipschitzWith.of_dist_le_mul (fun x y ↦ (dist_canonicalDilationCircle L s x y).le)
  exact h.continuous

def canonicalDilationTorus (L s : SideLength) (x : Torus L) : Torus (canonicalDilationSide L s) :=
  fun j ↦ canonicalDilationCircle L s (x j)

def canonicalDilationConfiguration (b : Box) (s : SideLength) (X : Configuration b) :
    Configuration (canonicalDilationBox b s) :=
  fun i ↦ canonicalDilationTorus b.side s (X i)

theorem continuous_canonicalDilationConfiguration (b : Box) (s : SideLength) :
    Continuous (canonicalDilationConfiguration b s) :=
  continuous_pi (fun i ↦ continuous_pi (fun j ↦
    (continuous_canonicalDilationCircle b.side s).comp ((continuous_apply j).comp (continuous_apply i))))

theorem torusDistance_canonicalDilationTorus (L s : SideLength) (x y : Torus L) :
    torusDistance (canonicalDilationSide L s) (canonicalDilationTorus L s x) (canonicalDilationTorus L s y) =
      s.val * torusDistance L x y := by
  unfold torusDistance canonicalDilationTorus
  simp_rw [dist_canonicalDilationCircle, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq s.property.le]

theorem mem_hardSphereDomain_canonicalDilation (b : Box) (s : SideLength) (a : ℝ) (X : Configuration b) :
    canonicalDilationConfiguration b s X ∈ hardSphereDomain (canonicalDilationBox b s) (s.val * a) ↔
      X ∈ hardSphereDomain b a := by
  rw [mem_hardSphereDomain, mem_hardSphereDomain]
  simp only [canonicalDilationConfiguration, torusDistance_canonicalDilationTorus,
    mul_lt_mul_iff_of_pos_left s.property]

def canonicalDilationPath (b : Box) (s : SideLength) (ω : ConfigurationPath b.particles b.side) :
    ConfigurationPath b.particles (canonicalDilationSide b.side s) :=
  ⟨fun u ↦ canonicalDilationConfiguration b s (ω u),
    (continuous_canonicalDilationConfiguration b s).comp ω.continuous⟩

@[simp] theorem canonicalDilationPath_apply (b : Box) (s : SideLength)
    (ω : ConfigurationPath b.particles b.side) (u : Time) :
    canonicalDilationPath b s ω u = canonicalDilationConfiguration b s (ω u) := rfl

theorem mem_staysAllowed_canonicalDilation (b : Box) (s : SideLength) (a : ℝ)
    (ω : ConfigurationPath b.particles b.side) :
    canonicalDilationPath b s ω ∈ staysAllowed b.particles (canonicalDilationSide b.side s) (s.val * a) ↔
      ω ∈ staysAllowed b.particles b.side a := by
  change Set.range (canonicalDilationPath b s ω) ⊆ _ ↔ Set.range ω ⊆ _
  rw [Set.range_subset_iff, Set.range_subset_iff]
  refine forall_congr' (fun u ↦ ?_)
  exact (mem_hardSphereDomain (canonicalDilationBox b s) (s.val * a) _).symm.trans
    ((mem_hardSphereDomain_canonicalDilation b s a (ω u)).trans (mem_hardSphereDomain b a (ω u)))

end
end BoseEinstein
