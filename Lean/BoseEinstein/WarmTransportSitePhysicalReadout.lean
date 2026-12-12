import BoseEinstein.WarmTransportPhysicalShortArms
import BoseEinstein.CanonicalMarkedJointIrregularity

/-! Whole-period site tests read the reconstructed canonical elementary paths and cut vertices. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
variable [Fintype s.Exterior]

local notation "X" => Torus b.side
local notation "Y" => s.LiftedFreezeSample
local notation "Q" => s.PhysicalFreezePiece
local notation "V" => s.PhysicalFreezeVertex
local notation "t" => s.halfTime.val
local notation "data" => fun p ↦ (Prod.fst p, s.physicalFreezeRecord p)
local notation "path" => fun (p : Y) (j : Q) ↦ Prod.snd (s.reconstructPhysicalFreeze p) (s.edgeIndex j)
local notation "lift" => fun p j ↦ s.physicalFreezePath (data p) j

/-- Every actual strict visitor is also recorded by the canonical closed
ball hitting observable on its original phase and particle. -/
theorem pathVisitsBall_reconstructed_of_warmTransportPhysicalSiteVisitor (r : ℝ) (p : Y) (x : X) (j : Q)
    (hj : j ∈ s.warmTransportPhysicalSiteVisitors r p x) : pathVisitsBall b.side (200 * r) x 0 (path p j) := by
  obtain ⟨_, q, _, hq⟩ := Finset.mem_filter.mp hj
  refine ⟨openArmElapsedClock t q, ?_⟩
  rw [← s.physicalFreezePath_eq_reconstruct, OAI.HardSphere.torusDistance_comm]
  exact hq.le

set_option maxHeartbeats 1500000 in
omit [Fintype s.Exterior] in
/-- The exact projected modulus test controls the same elapsed-time
regularity predicate used by physical freezing. -/
theorem warmTransportPhysicalPieceRegular_of_projected (reg : ℝ) (p : Y) (j : Q)
    (hSide : ∀ d, goodSiteOscillationCutoff reg d < b.side.val / 2)
    (hGood : path p j ∉ goodSiteExactProjectedIrregular b.side t reg) :
    RegularPiece reg (fun q ↦ (WithLp.toLp 2 (lift p j (openArmElapsedClock t q)) : Position)) (Icc 0 t) := by
  let ζ : EuclideanPath := fun l ↦ ⟨fun q ↦ lift p j q l, (continuous_apply l).comp (lift p j).continuous⟩
  have hLift : IsPathLift (path p j) ζ := fun l q ↦ congrFun (s.physicalFreezePath_eq_reconstruct p j q) l
  have hNo := fun h ↦ hGood ((goodSiteLiftIrregular_iff_exactProjected hSide hLift).mp h)
  have hReg (d : Bool) : PieceOscillation (fun q ↦ (WithLp.toLp 2 (lift p j (openArmElapsedClock t q)) : Position))
      (Icc 0 t) (goodSiteOscillationTime reg d) (goodSiteOscillationCutoff reg d) := by
    intro a ha c hc hGap
    let A := openArmElapsedClock t a
    let B := openArmElapsedClock t c
    have hA : (A : ℝ) = a / t := openArmElapsedClock_val s.halfTime.property ha
    have hB : (B : ℝ) = c / t := openArmElapsedClock_val s.halfTime.property hc
    have hGap' : t * |(A : ℝ) - (B : ℝ)| ≤ goodSiteOscillationTime reg d := by
      rw [hA, hB, ← sub_div, abs_div, abs_of_pos s.halfTime.property, mul_div_cancel₀ _ s.halfTime.property.ne']
      exact hGap
    have hDiameter : liftedDiameter A B ζ ≤ goodSiteOscillationCutoff reg d :=
      le_of_not_gt (fun h ↦ hNo ⟨d, A, B, hGap', h⟩)
    refine le_trans ?_ hDiameter
    calc
      _ = liftedDiameterMap A B ζ (0, 1) := by
        rw [dist_eq_norm, ← WithLp.toLp_sub, EuclideanSpace.norm_eq]
        simp only [liftedDiameterMap, ContinuousMap.coe_mk, intervalTime_zero, intervalTime_one, Real.norm_eq_abs,
          sq_abs, ζ, A, B, Pi.sub_apply]
      _ ≤ liftedDiameter A B ζ := (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs, liftedDiameter] using
          ContinuousMap.norm_coe_le_norm (liftedDiameterMap A B ζ) (0, 1))
  exact ⟨hReg false, hReg true⟩

set_option maxHeartbeats 1600000 in
/-- The ordinary canonical site count, regularity and separation events
certify all local tests on the actual lifted freezing sample. -/
theorem warmTransportPhysicalSitePass_of_reconstructed (r reg clearance : ℝ) (cap visitors : ℕ)
    (p : Y) (x : X) (hSide : ∀ d, goodSiteOscillationCutoff reg d < b.side.val / 2)
    (hAnchor : ((Finset.univ : Finset (Bool × Fin b.particles)).filter (fun a ↦ a.1 = false ∧
      torusDistance b.side x (wholePeriodVertexPosition b s.first (s.reconstructPhysicalFreeze p).1 a) < 200 * r)).card ≤ cap)
    (hVisitors : ((Finset.univ : Finset (Bool × Fin b.particles)).filter (fun a ↦
      pathVisitsBall b.side (200 * r) x 0 ((s.reconstructPhysicalFreeze p).2 a))).card ≤ visitors)
    (hRegular : ∀ a : Bool × Fin b.particles, pathVisitsBall b.side (200 * r) x 0 ((s.reconstructPhysicalFreeze p).2 a) →
      (s.reconstructPhysicalFreeze p).2 a ∉ goodSiteExactProjectedIrregular b.side t reg)
    (hSeparated : ∀ a c : Bool × Fin b.particles, a ≠ c → a.1 = c.1 →
      torusDistance b.side x (wholePeriodVertexPosition b s.first (s.reconstructPhysicalFreeze p).1 a) < 200 * r →
      torusDistance b.side x (wholePeriodVertexPosition b s.first (s.reconstructPhysicalFreeze p).1 c) < 200 * r →
      clearance < torusDistance b.side (wholePeriodVertexPosition b s.first (s.reconstructPhysicalFreeze p).1 a)
        (wholePeriodVertexPosition b s.first (s.reconstructPhysicalFreeze p).1 c)) :
    s.WarmTransportPhysicalSitePass r reg clearance cap visitors p x := by
  constructor
  · refine (Finset.card_le_card_of_injOn s.physicalFreezeVertexIndex ?_ s.physicalFreezeVertexIndex.injective.injOn).trans hAnchor
    intro a ha
    obtain ⟨ha, hDist⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      have h := s.physicalFreezeAnchor_phase j
      cases e : (s.physicalFreezeVertexIndex (s.physicalFreezeAnchor j)).1
      · rfl
      · have hf : (0 : Fin 3) ≠ 1 := by decide
        exact False.elim (hf (by simpa only [physicalFreezeVertexPhase, e, ite_true] using h))
    · rwa [← s.physicalFreezeVertex_eq_reconstruct]
  · refine (Finset.card_le_card_of_injOn s.edgeIndex ?_ s.edgeIndex.injective.injOn).trans hVisitors
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.pathVisitsBall_reconstructed_of_warmTransportPhysicalSiteVisitor r p x j hj⟩
  · intro j hj hBad
    exact hBad (s.warmTransportPhysicalPieceRegular_of_projected reg p j hSide
      (hRegular (s.edgeIndex j) (s.pathVisitsBall_reconstructed_of_warmTransportPhysicalSiteVisitor r p x j hj)))
  · intro a c hNe hPhase hA hB
    have hPhase' : (s.physicalFreezeVertexIndex a).1 = (s.physicalFreezeVertexIndex c).1 := by
      have hf : (0 : Fin 3) ≠ 1 := by decide
      cases ha : (s.physicalFreezeVertexIndex a).1 <;> cases hc : (s.physicalFreezeVertexIndex c).1
      · rfl
      · exact False.elim (hf (by simpa only [physicalFreezeVertexPhase, ha, hc, Bool.false_eq_true, ite_true,
          ite_false] using hPhase.symm))
      · exact False.elim (hf (by simpa only [physicalFreezeVertexPhase, ha, hc, Bool.false_eq_true, ite_true,
          ite_false] using hPhase))
      · rfl
    change torusDistance b.side x (s.physicalFreezeVertex (p.1, s.physicalFreezeRecord p) a) < 200 * r at hA
    change torusDistance b.side x (s.physicalFreezeVertex (p.1, s.physicalFreezeRecord p) c) < 200 * r at hB
    change clearance < torusDistance b.side (s.physicalFreezeVertex (p.1, s.physicalFreezeRecord p) a)
      (s.physicalFreezeVertex (p.1, s.physicalFreezeRecord p) c)
    rw [s.physicalFreezeVertex_eq_reconstruct p a] at hA
    rw [s.physicalFreezeVertex_eq_reconstruct p c] at hB
    rw [s.physicalFreezeVertex_eq_reconstruct p a, s.physicalFreezeVertex_eq_reconstruct p c]
    have hNe' : s.physicalFreezeVertexIndex a ≠ s.physicalFreezeVertexIndex c :=
      fun h ↦ hNe (s.physicalFreezeVertexIndex.injective h)
    exact hSeparated (s.physicalFreezeVertexIndex a) (s.physicalFreezeVertexIndex c) hNe' hPhase' hA hB

end
end BoseEinstein.OpenArmWholePeriodStitch
