import BoseEinstein.GoodSiteWitnessSparsityProbability
import BoseEinstein.GoodSiteRouteAcceptanceHierarchy

/-!
# Witness bounds on the routing hierarchy

The natural coordinates used for counting witness leaves agree with
the finite coordinates obtained by traversing subdivision addresses.
-/

namespace BoseEinstein.GoodSiteWitness

open BadBlock GoodSiteRouting MeasureTheory
open scoped Classical ENNReal

private theorem cast_child_value {n m : ℕ} (h : n = m) (x : Child n) (i : Axis) :
    ((Equiv.cast (congrArg Child h) x) i).val = (x i).val := by
  subst m
  rfl

private theorem nextPoint_value {b l : ℕ} (x : Child (b ^ l)) (c : Child b) (i : Axis) :
    (nextPoint b l (x, c) i).val = (x i).val * b + (c i).val := by
  change ((Equiv.cast (congrArg Child (Nat.pow_succ b l).symm) (finePoint (x, c))) i).val = _
  rw [cast_child_value (Nat.pow_succ b l).symm]
  rfl

theorem place_followAddress {b : ℕ} (d l : ℕ) (x : Child (b ^ l))
    (a : Address (Child b) d) :
    place (fun i ↦ (x i).val) a = fun i ↦ (followAddress d l x a i).val := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih =>
    have hNext : (fun i ↦ (x i).val * b + (a 0 i).val) =
        fun i ↦ (nextPoint b l (x, a 0) i).val := funext fun i ↦ (nextPoint_value x (a 0) i).symm
    funext i
    change place (fun k ↦ (x k).val * b + (a 0 k).val) (Fin.tail a) i = _
    rw [hNext, congrFun (ih (l + 1) (nextPoint b l (x, a 0)) (Fin.tail a)) i]
    let h : b ^ (l + 1 + d) = b ^ (l + (d + 1)) := congrArg (fun k ↦ b ^ k) (by omega)
    change (followAddress d (l + 1) (nextPoint b l (x, a 0)) (Fin.tail a) i).val =
      ((Equiv.cast (congrArg Child h)
        (followAddress d (l + 1) (nextPoint b l (x, a 0)) (Fin.tail a))) i).val
    exact (cast_child_value h _ i).symm

variable {I : Type*} {b l J j : ℕ}

/-- The prescribed block at its level in the routing hierarchy. -/
def Placement.latticeBlock (P : Placement I b (b ^ l) J j) (a : I) :
    Child (b ^ (l + (J - j))) := fun i ↦ ⟨P.base a i, by
  rw [pow_add]
  exact (fineCoord (P.coarse a i) (P.block a i)).isLt⟩

theorem Placement.site_followAddress (P : Placement I b (b ^ l) J j) (a : I)
    (q : Address (Child b) j) :
    P.site a q = fun i ↦ (followAddress j (l + (J - j)) (P.latticeBlock a) q i).val :=
  place_followAddress j (l + (J - j)) (P.latticeBlock a) q

/-- The joint witness bound for recursive badness on the routing grid. -/
theorem Placement.measure_forall_recursiveBad_le {Ω : Type*} [MeasurableSpace Ω]
    [Fintype I] [Nonempty I] (P : Placement I b (b ^ l) J j)
    (hb : 0 < b) (hj : j ≤ J)
    (hSeparated : ∀ a a', a ≠ a' → ¬ PeriodicNear 30 (P.coarse a) (P.coarse a'))
    {R ν : ℝ} (hR : R ≤ (b : ℝ) ^ J) (hν : 0 ≤ ν) (hνb : (b : ℝ) ^ ν = 2)
    (μ : Measure Ω) (bad : Ω → Position → Prop) (p : ℝ≥0∞)
    (hBad : ∀ S : Finset Position, BalancedPeriodicSites (b ^ l) (b ^ J) R ν S →
      μ {ω | ∀ x ∈ S, bad ω x} ≤ p ^ S.card) :
    μ {ω | ∀ a, recursiveBad (fun _ x ↦ bad ω (fun i ↦ (x i).val)) j (l + (J - j))
        (P.latticeBlock a)} ≤ (((b : ℝ≥0∞) ^ 6) * p) ^ (2 ^ j * Fintype.card I) := by
  have hEvents : {ω | ∀ a, recursiveBad (fun _ x ↦ bad ω (fun i ↦ (x i).val))
      j (l + (J - j)) (P.latticeBlock a)} =
      {ω | ∀ a, IsBad GoodSiteRouting.Separated j (fun q ↦ bad ω (P.site a q))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, recursiveBad_iff_isBad, P.site_followAddress]
  rw [hEvents]
  exact P.measure_forall_isBad_le hb hj hSeparated hR hν hνb μ bad p hBad

/-- A specified block below or at the coarse scale satisfies the same
double-exponential badness estimate, including when it lies on an
endpoint's ancestor chain. -/
theorem measure_recursiveBad_le_of_balanced {Ω : Type*} [MeasurableSpace Ω]
    (hb : 0 < b) (hj : j ≤ J) (u : Child (b ^ (l + (J - j))))
    {R ν : ℝ} (hR : R ≤ (b : ℝ) ^ J) (hν : 0 ≤ ν) (hνb : (b : ℝ) ^ ν = 2)
    (μ : Measure Ω) (bad : Ω → Position → Prop) (p : ℝ≥0∞)
    (hBad : ∀ S : Finset Position, BalancedPeriodicSites (b ^ l) (b ^ J) R ν S →
      μ {ω | ∀ x ∈ S, bad ω x} ≤ p ^ S.card) :
    μ {ω | recursiveBad (fun _ x ↦ bad ω (fun i ↦ (x i).val)) j (l + (J - j)) u} ≤
      (((b : ℝ≥0∞) ^ 6) * p) ^ (2 ^ j : ℕ) := by
  have hPow : 0 < b ^ (J - j) := pow_pos hb _
  let P : Placement Unit b (b ^ l) J j :=
    ⟨⟨fun _ i ↦ ⟨(u i).val / b ^ (J - j), (Nat.div_lt_iff_lt_mul hPow).2 (by
        simpa only [← pow_add] using (u i).isLt)⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      fun _ i ↦ ⟨(u i).val % b ^ (J - j), Nat.mod_lt _ hPow⟩⟩
  have hBlock : ∀ a, P.latticeBlock a = u := by
    intro a
    funext i
    apply Fin.ext
    change (u i).val / b ^ (J - j) * b ^ (J - j) + (u i).val % b ^ (J - j) = (u i).val
    simpa only [mul_comm] using Nat.div_add_mod (u i).val (b ^ (J - j))
  simpa only [hBlock, forall_const, Fintype.card_unit, mul_one] using
    P.measure_forall_recursiveBad_le hb hj
      (fun a a' h ↦ (h (Subsingleton.elim a a')).elim) hR hν hνb μ bad p hBad

end BoseEinstein.GoodSiteWitness
