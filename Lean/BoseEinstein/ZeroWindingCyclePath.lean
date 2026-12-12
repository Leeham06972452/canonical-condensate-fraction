import BoseEinstein.PinnedBridgeMultistep
import BoseEinstein.ClosedCycleInsertion
import BoseEinstein.UniformRootContact
import BoseEinstein.PinnedBridgeSmallRange
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Path geometry of a uniformly rooted zero-winding cycle

Slicing a single Euclidean Brownian bridge of duration `2 * k * t` at a
uniform root embeds into the `k`-particle closed-loop sample space.
Both branches match `UniformRootContact` increment paths, and equal-phase
self-contacts lie inside `pinnedBridgeTorusContact`.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- Even half-leg index `2 * i` in `Fin (2 * k)` corresponding to branch 1 of leg `i`. -/
def cycleEvenIdx {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨2 * i.val, by omega⟩

/-- Odd half-leg index `2 * i + 1` in `Fin (2 * k)` corresponding to branch 2 of leg `i`. -/
def cycleOddIdx {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨2 * i.val + 1, by omega⟩

theorem finRotate_val_of_lt {k : ℕ} (i : Fin k) (hlt : i.val + 1 < k) :
    (finRotate k i).val = i.val + 1 := by
  cases k with
  | zero => exact i.elim0
  | succ m =>
    have hne : i ≠ Fin.last m := fun h ↦ by subst h; simp at hlt
    rw [coe_finRotate, ite_eq_right hne]

theorem finRotate_eq_zero_of_last {k : ℕ} (hk : 0 < k) (i : Fin k) (heq : i.val + 1 = k) :
    finRotate k i = ⟨0, hk⟩ := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ m =>
    have hl : i = Fin.last m := Fin.ext (by simp; omega)
    subst hl
    apply Fin.ext
    simp

/-- Measurable integer winding matching a Euclidean displacement between two circle points. -/
def windingOfDisp (L : SideLength) (x y : AddCircle L.val) (d : ℝ) : ℤ :=
  Int.floor ((d - liftedCoordinate L (y - x)) / L.val + 1 / 2)

theorem measurable_windingOfDisp (L : SideLength) :
    Measurable (fun p : (AddCircle L.val × AddCircle L.val) × ℝ ↦
      windingOfDisp L p.1.1 p.1.2 p.2) := by
  unfold windingOfDisp
  have h1 : Measurable (fun p : (AddCircle L.val × AddCircle L.val) × ℝ ↦
      liftedCoordinate L (p.1.2 - p.1.1)) :=
    (measurable_liftedCoordinate L).comp (measurable_fst.snd.sub measurable_fst.fst)
  exact Int.measurable_floor.comp (((measurable_snd.sub h1).div_const L.val).add_const (1 / 2))

theorem windingOfDisp_spec (L : SideLength) (x y : AddCircle L.val) (d : ℝ)
    (h : x + (d : AddCircle L.val) = y) :
    liftedCoordinate L (y - x) + (windingOfDisp L x y d : ℝ) * L.val = d := by
  have hL := L.property
  have hx : ((liftedCoordinate L (y - x) : ℝ) : AddCircle L.val) = y - x :=
    (AddCircle.equivIco L.val 0).symm_apply_apply (y - x)
  have hd : (d : AddCircle L.val) = y - x := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
  have hzero : ((d - liftedCoordinate L (y - x) : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hd, hx, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := L.val) (x := d - liftedCoordinate L (y - x))).mp hzero
  rw [zsmul_eq_mul] at hm
  have hdiv : (d - liftedCoordinate L (y - x)) / L.val = (m : ℝ) := by
    rw [← hm]; field_simp [hL.ne']
  have hfl : windingOfDisp L x y d = m := by
    unfold windingOfDisp
    rw [hdiv]
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [hfl]
  linarith

theorem windingOfDisp_unique (L : SideLength) (x y : AddCircle L.val) (n : ℤ) :
    windingOfDisp L x y (liftedCoordinate L (y - x) + (n : ℝ) * L.val) = n := by
  have hL := L.property
  unfold windingOfDisp
  have hdiv : (liftedCoordinate L (y - x) + (n : ℝ) * L.val - liftedCoordinate L (y - x)) / L.val =
      (n : ℝ) := by
    rw [add_sub_cancel_left]; field_simp [hL.ne']
  rw [hdiv]
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- Position along the zero-winding lifted cycle of duration `2 * k * t`. -/
def zeroWindingCyclePos (b : Box) (t : ℝ) (k : ℕ) (x₀ : Torus b.side)
    (β : OAI.HardSphere.Bridge.Noise) (s : Time) : Torus b.side :=
  fun a ↦ x₀ a + ((Real.sqrt (2 * ((2 * k : ℕ) * t)) * β a s : ℝ) : AddCircle b.side.val)

theorem measurable_zeroWindingCyclePos (b : Box) (t : ℝ) (k : ℕ) (s : Time) :
    Measurable (fun p : Torus b.side × OAI.HardSphere.Bridge.Noise ↦
      zeroWindingCyclePos b t k p.1 p.2 s) := by
  apply measurable_pi_iff.mpr
  intro a
  have h1 : Measurable (fun p : Torus b.side × OAI.HardSphere.Bridge.Noise ↦ p.1 a) :=
    (measurable_pi_apply a).comp measurable_fst
  have h2 : Measurable (fun p : Torus b.side × OAI.HardSphere.Bridge.Noise ↦
      Real.sqrt (2 * ((2 * k : ℕ) * t)) * p.2 a s) :=
    ((continuous_eval_const s).measurable.comp ((measurable_pi_apply a).comp measurable_snd)).const_mul _
  exact h1.add (AddCircle.measurable_mk'.comp h2)

/-- Embedding a rooted Euclidean bridge into the `k`-particle closed-loop sample space. -/
def zeroWindingCycleSample (b : Box) (t : ℝ) {k : ℕ} (_hk : 0 < k)
    (p : Torus b.side × OAI.HardSphere.Bridge.Noise) : LoopPathSample (b.withParticles k) :=
  let B := b.withParticles k
  let Y : Configuration B := fun i ↦ zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleEvenIdx i) 0)
  let X : Configuration B := fun i ↦ zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleOddIdx i) 0)
  let n₁ : Direction B → ℤ := fun q ↦
    windingOfDisp b.side (X q.1 q.2) (Y q.1 q.2) (-bridgeAllStepDisp t (p.2 q.2) (cycleEvenIdx q.1))
  let n₂ : Direction B → ℤ := fun q ↦
    windingOfDisp b.side (X q.1 q.2) (Y (finRotate k q.1) q.2)
      (bridgeAllStepDisp t (p.2 q.2) (cycleOddIdx q.1))
  let η₁ : CoordinatePaths k := fun q ↦ (bridgeStepPiece (p.2 q.2) (cycleEvenIdx q.1)).comp reverseTime
  let η₂ : CoordinatePaths k := fun q ↦ bridgeStepPiece (p.2 q.2) (cycleOddIdx q.1)
  ((X, Y), ((n₁, η₁), (n₂, η₂)))

theorem measurable_zeroWindingCycleSample (b : Box) (t : ℝ) {k : ℕ} (hk : 0 < k) :
    Measurable (zeroWindingCycleSample b t hk) := by
  let B := b.withParticles k
  have hY : Measurable (fun p : Torus b.side × OAI.HardSphere.Bridge.Noise ↦
      (fun i : Fin k ↦ zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleEvenIdx i) 0))) :=
    measurable_pi_iff.mpr fun i ↦ measurable_zeroWindingCyclePos b t k (meshTime (cycleEvenIdx i) 0)
  have hX : Measurable (fun p : Torus b.side × OAI.HardSphere.Bridge.Noise ↦
      (fun i : Fin k ↦ zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleOddIdx i) 0))) :=
    measurable_pi_iff.mpr fun i ↦ measurable_zeroWindingCyclePos b t k (meshTime (cycleOddIdx i) 0)
  have hRev : Continuous (fun w : C(Time, ℝ) ↦ w.comp reverseTime) :=
    (ContinuousMap.compCLM ℝ ℝ reverseTime).continuous
  have hn₁ : Measurable (fun p : Torus b.side × OAI.HardSphere.Bridge.Noise ↦ fun q : Direction B ↦
      windingOfDisp b.side
        (zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleOddIdx q.1) 0) q.2)
        (zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleEvenIdx q.1) 0) q.2)
        (-bridgeAllStepDisp t (p.2 q.2) (cycleEvenIdx q.1))) :=
    measurable_pi_iff.mpr fun q ↦ (measurable_windingOfDisp b.side).comp
      ((((measurable_pi_apply q.2).comp (measurable_zeroWindingCyclePos b t k _)).prodMk
        ((measurable_pi_apply q.2).comp (measurable_zeroWindingCyclePos b t k _))).prodMk
        (((measurable_bridgeAllStepDisp t (cycleEvenIdx q.1)).comp
          ((measurable_pi_apply q.2).comp measurable_snd)).neg))
  have hn₂ : Measurable (fun p : Torus b.side × OAI.HardSphere.Bridge.Noise ↦ fun q : Direction B ↦
      windingOfDisp b.side
        (zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleOddIdx q.1) 0) q.2)
        (zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleEvenIdx (finRotate k q.1)) 0) q.2)
        (bridgeAllStepDisp t (p.2 q.2) (cycleOddIdx q.1))) :=
    measurable_pi_iff.mpr fun q ↦ (measurable_windingOfDisp b.side).comp
      ((((measurable_pi_apply q.2).comp (measurable_zeroWindingCyclePos b t k _)).prodMk
        ((measurable_pi_apply q.2).comp (measurable_zeroWindingCyclePos b t k _))).prodMk
        ((measurable_bridgeAllStepDisp t (cycleOddIdx q.1)).comp
          ((measurable_pi_apply q.2).comp measurable_snd)))
  have hη₁ : Measurable (fun p : Torus b.side × OAI.HardSphere.Bridge.Noise ↦ fun q : Direction B ↦
      (bridgeStepPiece (p.2 q.2) (cycleEvenIdx q.1)).comp reverseTime) :=
    measurable_pi_iff.mpr fun q ↦ hRev.measurable.comp
      ((measurable_bridgeStepPiece (cycleEvenIdx q.1)).comp ((measurable_pi_apply q.2).comp measurable_snd))
  have hη₂ : Measurable (fun p : Torus b.side × OAI.HardSphere.Bridge.Noise ↦ fun q : Direction B ↦
      bridgeStepPiece (p.2 q.2) (cycleOddIdx q.1)) :=
    measurable_pi_iff.mpr fun q ↦
      (measurable_bridgeStepPiece (cycleOddIdx q.1)).comp ((measurable_pi_apply q.2).comp measurable_snd)
  exact (hX.prodMk hY).prodMk ((hn₁.prodMk hη₁).prodMk (hn₂.prodMk hη₂))

/-- The probability law of a uniformly rooted zero-winding `k`-cycle. -/
def zeroWindingCycleLaw (b : Box) (t : ℝ) {k : ℕ} (hk : 0 < k) :
    Measure (LoopPathSample (b.withParticles k)) :=
  ((uniformInsertedRoot b.side).prod OAI.HardSphere.Bridge.law).map (zeroWindingCycleSample b t hk)

instance (b : Box) (t : ℝ) {k : ℕ} (hk : 0 < k) :
    IsProbabilityMeasure (zeroWindingCycleLaw b t hk) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_zeroWindingCycleSample b t hk).aemeasurable).mpr
    inferInstance

private theorem meshTime_even_one {k : ℕ} (i : Fin k) :
    meshTime (cycleEvenIdx i) 1 = meshTime (cycleOddIdx i) 0 := by
  apply Subtype.ext
  simp [meshTime, cycleEvenIdx, cycleOddIdx]

private theorem meshTime_odd_one {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (i.val + 1 < k ∧ meshTime (cycleOddIdx i) 1 = meshTime (cycleEvenIdx (finRotate k i)) 0) ∨
    (i.val + 1 = k ∧ meshTime (cycleOddIdx i) 1 = 1 ∧ meshTime (cycleEvenIdx (finRotate k i)) 0 = 0) := by
  by_cases hlt : i.val + 1 < k
  · left
    refine ⟨hlt, ?_⟩
    have hrot := finRotate_val_of_lt i hlt
    apply Subtype.ext
    simp only [meshTime, cycleOddIdx, cycleEvenIdx, hrot, Set.Icc.coe_one, Set.Icc.coe_zero, add_zero]
    push_cast; ring
  · right
    have heq : i.val + 1 = k := by omega
    have hrot := finRotate_eq_zero_of_last hk i heq
    refine ⟨heq, ?_, ?_⟩
    · apply Subtype.ext
      simp only [meshTime, cycleOddIdx, Set.Icc.coe_one]
      have hk' : (0 : ℝ) < (2 * k : ℕ) := by positivity
      have hnum : ((2 * i.val + 1 : ℕ) : ℝ) + 1 = ((2 * k : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * i.val + 1 + 1 = 2 * k by omega)
      rw [hnum, div_self hk'.ne']
    · apply Subtype.ext
      rw [hrot]
      simp [meshTime, cycleEvenIdx]

/-- Branch 1 of a zero-winding sample traverses the even half-legs in reverse. -/
theorem zeroWindingCycleSample_branch1_path (b : Box) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 0 < k)
    (p : Torus b.side × OAI.HardSphere.Bridge.Noise) (u : Time) (i : Fin k) :
    loopBranchPath (b.withParticles k) t (zeroWindingCycleSample b t hk p).1
        (zeroWindingCycleSample b t hk p).2.1 u i =
      zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleEvenIdx i) (reverseTime u)) := by
  let B := b.withParticles k
  let q := zeroWindingCycleSample b t hk p
  funext a
  have hEnd : q.1.1 i a + ((-bridgeAllStepDisp t (p.2 a) (cycleEvenIdx i) : ℝ) : AddCircle b.side.val) =
      q.1.2 i a := by
    change zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleOddIdx i) 0) a + _ =
      zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleEvenIdx i) 0) a
    rw [← meshTime_even_one i]
    simp only [zeroWindingCyclePos, bridgeAllStepDisp, ← mul_neg, neg_sub]
    rw [add_assoc, ← AddCircle.coe_add]
    congr 2; ring
  have hW : windingDisplacement B q.1 q.2.1.1 (i, a) = -bridgeAllStepDisp t (p.2 a) (cycleEvenIdx i) :=
    windingOfDisp_spec b.side (q.1.1 i a) (q.1.2 i a) (-bridgeAllStepDisp t (p.2 a) (cycleEvenIdx i)) hEnd
  change q.1.1 i a + (((u : ℝ) * windingDisplacement B q.1 q.2.1.1 (i, a) +
      Real.sqrt (2 * t) * (bridgeStepPiece (p.2 a) (cycleEvenIdx i) (reverseTime u)) : ℝ) :
        AddCircle b.side.val) =
    zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleEvenIdx i) (reverseTime u)) a
  rw [hW]
  have hsqrt : Real.sqrt (2 * t) * Real.sqrt ((2 * k : ℕ) : ℝ) = Real.sqrt (2 * (((2 * k : ℕ) : ℝ) * t)) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hrev : ((reverseTime u : Time) : ℝ) = 1 - (u : ℝ) := rfl
  have halg : (u : ℝ) * (-bridgeAllStepDisp t (p.2 a) (cycleEvenIdx i)) +
      Real.sqrt (2 * t) * bridgeStepPiece (p.2 a) (cycleEvenIdx i) (reverseTime u) =
      Real.sqrt (2 * (((2 * k : ℕ) : ℝ) * t)) *
        (p.2 a (meshTime (cycleEvenIdx i) (reverseTime u)) - p.2 a (meshTime (cycleEvenIdx i) 1)) := by
    simp only [bridgeAllStepDisp, bridgeStepPiece_apply, hrev]
    calc
      (u : ℝ) * -(Real.sqrt (2 * (((2 * k : ℕ) : ℝ) * t)) *
          (p.2 a (meshTime (cycleEvenIdx i) 1) - p.2 a (meshTime (cycleEvenIdx i) 0))) +
        Real.sqrt (2 * t) * (Real.sqrt ((2 * k : ℕ) : ℝ) *
          (p.2 a (meshTime (cycleEvenIdx i) (reverseTime u)) -
            (1 - (1 - (u : ℝ))) * p.2 a (meshTime (cycleEvenIdx i) 0) -
            (1 - (u : ℝ)) * p.2 a (meshTime (cycleEvenIdx i) 1)))
        = Real.sqrt (2 * (((2 * k : ℕ) : ℝ) * t)) *
            (-(u : ℝ) * (p.2 a (meshTime (cycleEvenIdx i) 1) - p.2 a (meshTime (cycleEvenIdx i) 0))) +
          (Real.sqrt (2 * t) * Real.sqrt ((2 * k : ℕ) : ℝ)) *
            (p.2 a (meshTime (cycleEvenIdx i) (reverseTime u)) -
              (1 - (1 - (u : ℝ))) * p.2 a (meshTime (cycleEvenIdx i) 0) -
              (1 - (u : ℝ)) * p.2 a (meshTime (cycleEvenIdx i) 1)) := by ring
      _ = _ := by rw [hsqrt]; ring
  rw [halg]
  change zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleOddIdx i) 0) a + _ = _
  rw [← meshTime_even_one i]
  simp only [zeroWindingCyclePos]
  rw [add_assoc, ← AddCircle.coe_add]
  congr 2; ring

/-- Branch 2 of a zero-winding sample traverses the odd half-legs forward. -/
theorem zeroWindingCycleSample_branch2_path (b : Box) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 0 < k)
    (p : Torus b.side × OAI.HardSphere.Bridge.Noise)
    (hp : ∀ a : Fin 3, p.2 a 0 = 0 ∧ p.2 a 1 = 0) (u : Time) (i : Fin k) :
    loopBranchPath (b.withParticles k) t
        ((zeroWindingCycleSample b t hk p).1.1,
          relabelConfiguration (b.withParticles k) (finRotate k) (zeroWindingCycleSample b t hk p).1.2)
        (zeroWindingCycleSample b t hk p).2.2 u i =
      zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleOddIdx i) u) := by
  let B := b.withParticles k
  let q := zeroWindingCycleSample b t hk p
  funext a
  have hY : q.1.2 (finRotate k i) a = zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleOddIdx i) 1) a := by
    rcases meshTime_odd_one hk i with ⟨_, hm⟩ | ⟨_, h1, h0⟩
    · change zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleEvenIdx (finRotate k i)) 0) a = _
      rw [hm]
    · change zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleEvenIdx (finRotate k i)) 0) a = _
      rw [h0, h1]
      simp only [zeroWindingCyclePos, (hp a).1, (hp a).2]
  have hEnd : q.1.1 i a + ((bridgeAllStepDisp t (p.2 a) (cycleOddIdx i) : ℝ) : AddCircle b.side.val) =
      q.1.2 (finRotate k i) a := by
    rw [hY]
    change zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleOddIdx i) 0) a + _ = _
    simp only [zeroWindingCyclePos, bridgeAllStepDisp]
    rw [add_assoc, ← AddCircle.coe_add]
    congr 2; ring
  have hW : windingDisplacement B (q.1.1, relabelConfiguration B (finRotate k) q.1.2) q.2.2.1 (i, a) =
      bridgeAllStepDisp t (p.2 a) (cycleOddIdx i) := by
    have hspec := windingOfDisp_spec b.side (q.1.1 i a) (q.1.2 (finRotate k i) a)
      (bridgeAllStepDisp t (p.2 a) (cycleOddIdx i)) hEnd
    have heq : relabelConfiguration B (finRotate k) q.1.2 i a = q.1.2 (finRotate k i) a :=
      congrFun (relabelConfiguration_apply B (finRotate k) q.1.2 i) a
    change liftedCoordinate b.side (relabelConfiguration B (finRotate k) q.1.2 i a - q.1.1 i a) +
      (windingOfDisp b.side (q.1.1 i a) (q.1.2 (finRotate k i) a)
        (bridgeAllStepDisp t (p.2 a) (cycleOddIdx i)) : ℝ) * b.side.val =
      bridgeAllStepDisp t (p.2 a) (cycleOddIdx i)
    rw [heq]
    exact hspec
  change q.1.1 i a + (((u : ℝ) * windingDisplacement B
      (q.1.1, relabelConfiguration B (finRotate k) q.1.2) q.2.2.1 (i, a) +
      Real.sqrt (2 * t) * bridgeStepPiece (p.2 a) (cycleOddIdx i) u : ℝ) : AddCircle b.side.val) =
    zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleOddIdx i) u) a
  rw [hW, ← bridge_step_reconstruct ht (p.2 a) (cycleOddIdx i) u]
  change zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleOddIdx i) 0) a + _ = _
  simp only [zeroWindingCyclePos]
  rw [add_assoc, ← AddCircle.coe_add]
  congr 2; ring

/-- Writing branch 1 of leg `i` as a translated half-increment path for `UniformRootContact`. -/
def insertedBranch1HalfPath (b : Box) (t : ℝ) {k : ℕ} (i : Fin k)
    (β : OAI.HardSphere.Bridge.Noise) : TorusHalfPath b.side :=
  (fun a ↦ ((Real.sqrt (2 * ((2 * k : ℕ) * t)) * β a (meshTime (cycleEvenIdx i) 1) : ℝ) : AddCircle b.side.val),
    reverseHalfIncrement (bridgeStepIncrement t (cycleEvenIdx i) β))

/-- Writing branch 2 of leg `i` as a translated half-increment path for `UniformRootContact`. -/
def insertedBranch2HalfPath (b : Box) (t : ℝ) {k : ℕ} (i : Fin k)
    (β : OAI.HardSphere.Bridge.Noise) : TorusHalfPath b.side :=
  (fun a ↦ ((Real.sqrt (2 * ((2 * k : ℕ) * t)) * β a (meshTime (cycleOddIdx i) 0) : ℝ) : AddCircle b.side.val),
    bridgeStepIncrement t (cycleOddIdx i) β)

theorem measurable_insertedBranch1HalfPath (b : Box) (t : ℝ) {k : ℕ} (i : Fin k) :
    Measurable (insertedBranch1HalfPath b t i) := by
  have h1 : Measurable (fun β : OAI.HardSphere.Bridge.Noise ↦ fun a : Fin 3 ↦
      ((Real.sqrt (2 * ((2 * k : ℕ) * t)) * β a (meshTime (cycleEvenIdx i) 1) : ℝ) : AddCircle b.side.val)) :=
    measurable_pi_iff.mpr fun a ↦ AddCircle.measurable_mk'.comp
      (((continuous_eval_const _).measurable.comp (measurable_pi_apply a)).const_mul _)
  have h2 : Measurable (fun β : OAI.HardSphere.Bridge.Noise ↦
      reverseHalfIncrement (bridgeStepIncrement t (cycleEvenIdx i) β)) :=
    (measurePreserving_reverseHalfIncrement t).measurable.comp
      (measurable_bridgeStepIncrement t (cycleEvenIdx i))
  exact h1.prodMk h2

theorem measurable_insertedBranch2HalfPath (b : Box) (t : ℝ) {k : ℕ} (i : Fin k) :
    Measurable (insertedBranch2HalfPath b t i) := by
  have h1 : Measurable (fun β : OAI.HardSphere.Bridge.Noise ↦ fun a : Fin 3 ↦
      ((Real.sqrt (2 * ((2 * k : ℕ) * t)) * β a (meshTime (cycleOddIdx i) 0) : ℝ) : AddCircle b.side.val)) :=
    measurable_pi_iff.mpr fun a ↦ AddCircle.measurable_mk'.comp
      (((continuous_eval_const _).measurable.comp (measurable_pi_apply a)).const_mul _)
  exact h1.prodMk (measurable_bridgeStepIncrement t (cycleOddIdx i))

theorem torusIncrementPath_insertedBranch1 (b : Box) (t : ℝ) {k : ℕ} (i : Fin k)
    (x₀ : Torus b.side) (β : OAI.HardSphere.Bridge.Noise) (u : Time) :
    torusIncrementPath b.side (x₀ + (insertedBranch1HalfPath b t i β).1)
        (insertedBranch1HalfPath b t i β).2 u =
      zeroWindingCyclePos b t k x₀ β (meshTime (cycleEvenIdx i) (reverseTime u)) := by
  funext a
  simp only [torusIncrementPath, insertedBranch1HalfPath, reverseHalfIncrement, reverseIncrements_apply,
    bridgeStepIncrement, ContinuousMap.coe_mk, zeroWindingCyclePos, Pi.add_apply]
  rw [add_assoc, ← AddCircle.coe_add]
  congr 2; ring

theorem torusIncrementPath_insertedBranch2 (b : Box) (t : ℝ) {k : ℕ} (i : Fin k)
    (x₀ : Torus b.side) (β : OAI.HardSphere.Bridge.Noise) (u : Time) :
    torusIncrementPath b.side (x₀ + (insertedBranch2HalfPath b t i β).1)
        (insertedBranch2HalfPath b t i β).2 u =
      zeroWindingCyclePos b t k x₀ β (meshTime (cycleOddIdx i) u) := by
  funext a
  simp only [torusIncrementPath, insertedBranch2HalfPath, bridgeStepIncrement, ContinuousMap.coe_mk,
    zeroWindingCyclePos, Pi.add_apply]
  rw [add_assoc, ← AddCircle.coe_add]
  congr 2; ring

/-- Equal-phase self-contact on either branch lies inside `pinnedBridgeTorusContact`. -/
theorem selfContact_mem_pinnedBridgeTorusContact (b : Box) (t R : ℝ) {k : ℕ}
    (x₀ : Torus b.side) (β : OAI.HardSphere.Bridge.Noise) (i j : Fin k) (u : Time)
    (h : torusDistance b.side
        (zeroWindingCyclePos b t k x₀ β (meshTime (cycleEvenIdx i) (reverseTime u)))
        (zeroWindingCyclePos b t k x₀ β (meshTime (cycleEvenIdx j) (reverseTime u))) ≤ R ∨
      torusDistance b.side
        (zeroWindingCyclePos b t k x₀ β (meshTime (cycleOddIdx i) u))
        (zeroWindingCyclePos b t k x₀ β (meshTime (cycleOddIdx j) u)) ≤ R) :
    β ∈ pinnedBridgeTorusContact b.side ((2 * k : ℕ) * t) R i j := by
  have hShift (s₁ s₂ : Time) :
      torusDistance b.side (zeroWindingCyclePos b t k x₀ β s₁) (zeroWindingCyclePos b t k x₀ β s₂) =
        torusDistance b.side
          (fun a ↦ ((Real.sqrt (2 * ((2 * k : ℕ) * t)) * β a s₁ : ℝ) : AddCircle b.side.val))
          (fun a ↦ ((Real.sqrt (2 * ((2 * k : ℕ) * t)) * β a s₂ : ℝ) : AddCircle b.side.val)) := by
    unfold torusDistance zeroWindingCyclePos
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
  rcases h with h1 | h2
  · let q : Time := ⟨(1 - (u : ℝ)) / 2, ⟨by linarith [u.property.2], by linarith [u.property.1]⟩⟩
    have hm (r : Fin k) : meshTime (cycleEvenIdx r) (reverseTime u) = meshTime r q := by
      apply Subtype.ext
      have hk : (0 : ℝ) < k := Nat.cast_pos.mpr r.pos
      simp only [meshTime, cycleEvenIdx, reverseTime, ContinuousMap.coe_mk, q, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hk.ne']
    rw [hShift, hm i, hm j] at h1
    exact ⟨q, h1⟩
  · let q : Time := ⟨(1 + (u : ℝ)) / 2, ⟨by linarith [u.property.1], by linarith [u.property.2]⟩⟩
    have hm (r : Fin k) : meshTime (cycleOddIdx r) u = meshTime r q := by
      apply Subtype.ext
      have hk : (0 : ℝ) < k := Nat.cast_pos.mpr r.pos
      simp only [meshTime, cycleOddIdx, q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hk.ne']; ring
    rw [hShift, hm i, hm j] at h2
    exact ⟨q, h2⟩

end
end BoseEinstein
