import BoseEinstein.SparseProbeRootInitialBinMajorant
import BoseEinstein.SparseProbeBathContact

/-! The same reference noise can be used for all probe cells. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

noncomputable section

open private SparseProbePhysicalBinRecord from BoseEinstein.SparseProbePhysicalBridgeBinVectorMajorant

/-- Standardized noise for both Gaussian draws and the entire internal
fluctuation of a reference path. -/
abbrev SparseProbeReferenceNoise := Fin 3 → ((ℝ × ℝ) × C(Time, ℝ))

def sparseProbeReferenceNoiseLaw : Measure SparseProbeReferenceNoise :=
  Measure.pi (fun _ : Fin 3 ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod bridgeLaw)

instance sparseProbeReferenceNoiseLaw_probability : IsProbabilityMeasure sparseProbeReferenceNoiseLaw := by
  unfold sparseProbeReferenceNoiseLaw
  infer_instance

/-- Move and rescale the same standard noise for every center and
variance. This also covers an initial pin with zero start variance. -/
def sparseProbeReferenceRecordFromNoise (center : Point) (v d : ℝ≥0) (σ : ℝ)
    (ω : SparseProbeReferenceNoise) : SparseProbePhysicalBinRecord :=
  fun j ↦ ((center j + Real.sqrt (2 * (v : ℝ)) * (ω j).1.1,
    Real.sqrt (4 * (d : ℝ)) * (ω j).1.2), σ • (ω j).2)

theorem measurable_sparseProbeReferenceRecordFromNoise (center : Point) (v d : ℝ≥0) (σ : ℝ) :
    Measurable (sparseProbeReferenceRecordFromNoise center v d σ) := by
  apply Measurable.of_eval
  intro j
  unfold sparseProbeReferenceRecordFromNoise
  fun_prop

private theorem sparseProbe_standardGaussian_map_scale_shift (a : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun x ↦ a + Real.sqrt (v : ℝ) * x) = gaussianReal a v := by
  have hA : Measurable (fun x : ℝ ↦ a + x) := by fun_prop
  have hS : Measurable (fun x : ℝ ↦ Real.sqrt (v : ℝ) * x) := by fun_prop
  change (gaussianReal 0 1).map ((fun x : ℝ ↦ a + x) ∘ (fun x : ℝ ↦ Real.sqrt (v : ℝ) * x)) = _
  rw [← Measure.map_map hA hS, gaussianReal_map_const_mul, mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
  congr 1
  exact NNReal.eq (Real.sq_sqrt v.property)

/-- The standardized coupling has exactly the independently broadened
reference law used by the path majorant. -/
theorem map_sparseProbeReferenceRecordFromNoise (center : Point) (v d : ℝ≥0) (σ : ℝ) :
    sparseProbeReferenceNoiseLaw.map (sparseProbeReferenceRecordFromNoise center v d σ) =
      sparseProbeReferenceBinRecord center v d σ := by
  let A (j : Fin 3) (x : ℝ) := center j + Real.sqrt (2 * (v : ℝ)) * x
  let B (x : ℝ) := Real.sqrt (4 * (d : ℝ)) * x
  let C (f : C(Time, ℝ)) := σ • f
  have hA (j : Fin 3) : Measurable (A j) := by unfold A; fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  have hC : Measurable C := by unfold C; fun_prop
  have hA' (j : Fin 3) : (gaussianReal 0 1).map (A j) = gaussianReal (center j) (2 * v) := by
    simpa only [A, NNReal.coe_mul, NNReal.coe_ofNat] using
      sparseProbe_standardGaussian_map_scale_shift (center j) (2 * v)
  have hB' : (gaussianReal 0 1).map B = gaussianReal 0 (4 * d) := by
    simpa only [B, NNReal.coe_mul, NNReal.coe_ofNat, zero_add] using
      sparseProbe_standardGaussian_map_scale_shift 0 (4 * d)
  change (Measure.pi fun _ : Fin 3 ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod bridgeLaw).map
    (fun ω j ↦ Prod.map (Prod.map (A j) B) C (ω j)) = _
  rw [Measure.pi_map_pi (fun j ↦ (((hA j).prodMap hB).prodMap hC).aemeasurable)]
  unfold sparseProbeReferenceBinRecord
  congr 1
  funext j
  rw [← Measure.map_prod_map _ _ ((hA j).prodMap hB) hC, ← Measure.map_prod_map _ _ (hA j) hB, hA', hB']

/-- The reference path as a measurable function of the shared normalized
noise and the deterministic reference center. -/
def sparseProbeReferencePathFromNoise (L : SideLength) (center : Point) (v d : ℝ≥0) (σ : ℝ) :
    SparseProbeReferenceNoise → ConfigurationPath 1 L :=
  sparseProbeReadBinRecord L ∘ sparseProbeReferenceRecordFromNoise center v d σ

theorem measurable_sparseProbeReferencePathFromNoise (L : SideLength) (center : Point)
    (v d : ℝ≥0) (σ : ℝ) : Measurable (sparseProbeReferencePathFromNoise L center v d σ) :=
  (measurable_sparseProbeReadBinRecord L).comp (measurable_sparseProbeReferenceRecordFromNoise center v d σ)

theorem map_sparseProbeReferencePathFromNoise (L : SideLength) (center : Point) (v d : ℝ≥0) (σ : ℝ) :
    sparseProbeReferenceNoiseLaw.map (sparseProbeReferencePathFromNoise L center v d σ) =
      (sparseProbeReferenceBinRecord center v d σ).map (sparseProbeReadBinRecord L) := by
  rw [sparseProbeReferencePathFromNoise, ← Measure.map_map (measurable_sparseProbeReadBinRecord L)
    (measurable_sparseProbeReferenceRecordFromNoise center v d σ), map_sparseProbeReferenceRecordFromNoise]

/-- Use the Gaussian start as the spatial reference point for contact. -/
def sparseProbeReferencePathCenter (L : SideLength) (center : Point) (v : ℝ≥0)
    (ω : SparseProbeReferenceNoise) : Torus L :=
  localTorusPositionProject L (fun j ↦ center j + Real.sqrt (2 * (v : ℝ)) * (ω j).1.1)

/-- Standard path-size envelope, independent of the spatial center,
initial variance, and physical bin width. -/
def sparseProbeReferenceOscillation (ω : SparseProbeReferenceNoise) : ℝ :=
  ∑ j : Fin 3, (|(ω j).1.2| + ‖(ω j).2‖)

theorem sparseProbeReferenceOscillation_nonneg (ω : SparseProbeReferenceNoise) :
    0 ≤ sparseProbeReferenceOscillation ω := by unfold sparseProbeReferenceOscillation; positivity

/-- The reference path lies within a scale times the common
oscillation envelope around its Gaussian starting point. -/
theorem sparseProbeReferencePath_near_start (L : SideLength) (center : Point) (v d : ℝ≥0)
    (σ : ℝ) {u : ℝ} (hu : 0 ≤ u) (hD : Real.sqrt (4 * (d : ℝ)) ≤ u) (hσ : |σ| ≤ u)
    (ω : SparseProbeReferenceNoise) (q : Time) :
    torusDistance L (sparseProbeReferencePathCenter L center v ω)
      (sparseProbeReferencePathFromNoise L center v d σ ω q 0) ≤
      u * (3 * sparseProbeReferenceOscillation ω) := by
  let p := sparseProbeReferenceRecordFromNoise center v d σ ω
  let A (j : Fin 3) := (p j).1.1
  let B (j : Fin 3) := (q : ℝ) * (p j).1.2 + (p j).2 q
  have hPath : sparseProbeReferencePathFromNoise L center v d σ ω q 0 =
      localTorusPositionProject L (A + B) := by
    change localTorusPositionProject L (fun j ↦ (p j).1.1 + (q : ℝ) * (p j).1.2 + (p j).2 q) = _
    apply congrArg (localTorusPositionProject L)
    funext j
    change (p j).1.1 + (q : ℝ) * (p j).1.2 + (p j).2 q = A j + B j
    unfold A B
    ring
  change torusDistance L (localTorusPositionProject L A) _ ≤ _
  rw [hPath]
  have hPos : 0 ≤ u * sparseProbeReferenceOscillation ω :=
    mul_nonneg hu (sparseProbeReferenceOscillation_nonneg _)
  have hCoord (j : Fin 3) : dist (localTorusPositionProject L A j)
      (localTorusPositionProject L (A + B) j) ≤ u * sparseProbeReferenceOscillation ω := by
    have hNorm : dist (localTorusPositionProject L A j) (localTorusPositionProject L (A + B) j) ≤ |B j| := by
      rw [BoseEinstein.localTorusPositionProject_add, Pi.add_apply, dist_comm, dist_eq_norm, add_sub_cancel_left]
      change ‖((B j : ℝ) : AddCircle L.val)‖ ≤ |B j|
      rw [← Real.norm_eq_abs]
      exact QuotientAddGroup.norm_mk_le_norm
    refine hNorm.trans ?_
    have hZ : |(q : ℝ) * (Real.sqrt (4 * (d : ℝ)) * (ω j).1.2)| ≤ u * |(ω j).1.2| := by
      rw [abs_mul, abs_mul, abs_of_nonneg q.property.1, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_of_le_one_left (by positivity) q.property.2).trans
        (mul_le_mul_of_nonneg_right hD (abs_nonneg _))
    have hF : |σ * (ω j).2 q| ≤ u * ‖(ω j).2‖ := by
      rw [abs_mul, ← Real.norm_eq_abs ((ω j).2 q)]
      exact mul_le_mul hσ ((ω j).2.norm_coe_le_norm q) (norm_nonneg _) hu
    change |(q : ℝ) * (Real.sqrt (4 * (d : ℝ)) * (ω j).1.2) + σ * (ω j).2 q| ≤ _
    refine (abs_add_le _ _).trans ((add_le_add hZ hF).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i : Fin 3 ↦ |(ω i).1.2| + ‖(ω i).2‖)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)) hu
  have h := FreeVisits.torusDistance_le_three_of_coord L _ _ hPos hCoord
  exact h.trans_eq (by ring)

end
end BoseEinstein
