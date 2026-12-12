import BoseEinstein.HalfPeriodIncrements
import BoseEinstein.PathCovering
import OAI.Analysis.HardSphere.Bridges.NormalizedPrefix
import OAI.Analysis.HardSphere.Bridges.WienerGaussian

/-!
# A Gaussian bound for paths needing many covering balls

At a fixed cut, the two free increment pieces are independent.
If a path needs many balls, one of many equally short pieces must
leave the one-ball regime. Each piece obeys the Wiener supremum tail.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 500000 in
private theorem freeIncrementCoordinateLaw_map_split {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (freeIncrementCoordinateLaw (s+t)).map
      (fun w : C(Time, ℝ) ↦ (prefixMap (splitTime s t hs ht) w, suffixMap (splitTime s t hs ht) w)) =
      (freeIncrementCoordinateLaw s).prod (freeIncrementCoordinateLaw t) := by
  let u := splitTime s t hs ht
  let S (d : ℝ) (w : C(Time, ℝ)) := Real.sqrt (2*d) • w
  let U (w : C(Time, ℝ)) := (prefixMap u w, suffixMap u w)
  let V (w : C(Time, ℝ)) := (normalizedPrefix u w, normalizedSuffix u w)
  have hS (d : ℝ) : Measurable (S d) := by unfold S; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have hV : MeasurePreserving V wiener (wiener.prod wiener) :=
    normalized_split_preserving u (splitTime_pos s t hs ht) (splitTime_lt_one s t hs ht)
  let F := Prod.map (S s) (S t)
  have hF : Measurable F := (hS s).prodMap (hS t)
  have he : U ∘ S (s+t) = F ∘ V := by
    funext w
    simp only [U, F, V, S, Prod.map, Function.comp_apply, map_smul,
      normalizedPrefix, normalizedSuffix, smul_apply, smul_smul]
    rw [sqrt_split_left s t hs ht, sqrt_split_right s t hs ht]
  change (wiener.map (S (s+t))).map U = (wiener.map (S s)).prod (wiener.map (S t))
  rw [Measure.map_map hU (hS _), he, ← Measure.map_map hF hV.measurable, hV.map_eq,
    Measure.map_prod_map _ _ (hS s) (hS t)]

set_option maxHeartbeats 500000 in
theorem measurePreserving_splitIncrementPath {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    MeasurePreserving (splitIncrementPath (splitTime s t hs ht))
      (freeHalfIncrementLaw (s+t)) ((freeHalfIncrementLaw s).prod (freeHalfIncrementLaw t)) := by
  let u := splitTime s t hs ht
  let U (w : C(Time, ℝ)) := (prefixMap u w, suffixMap u w)
  let F (w : HalfIncrementPath) (j : Fin 3) := U (w j)
  have hU : Measurable U := by unfold U; fun_prop
  have hF : Measurable F := Measurable.of_eval fun j ↦ hU.comp (measurable_pi_apply j)
  have h := measurePreserving_arrowProdEquivProdArrow C(Time, ℝ) C(Time, ℝ) (Fin 3)
    (fun _ ↦ freeIncrementCoordinateLaw s) (fun _ ↦ freeIncrementCoordinateLaw t)
  refine ⟨(continuous_splitIncrementPath u).measurable, ?_⟩
  change (Measure.pi (fun _ : Fin 3 ↦ freeIncrementCoordinateLaw (s+t))).map
    (splitIncrementPath u) = (Measure.pi (fun _ : Fin 3 ↦ freeIncrementCoordinateLaw s)).prod
      (Measure.pi (fun _ : Fin 3 ↦ freeIncrementCoordinateLaw t))
  have hMap : (Measure.pi (fun _ : Fin 3 ↦ freeIncrementCoordinateLaw (s+t))).map F =
      Measure.pi (fun _ : Fin 3 ↦ (freeIncrementCoordinateLaw s).prod (freeIncrementCoordinateLaw t)) := by
    unfold F
    rw [Measure.pi_map_pi (fun _ ↦ hU.aemeasurable)]
    exact congrArg (fun μ : Measure (C(Time, ℝ) × C(Time, ℝ)) ↦ Measure.pi (fun _ : Fin 3 ↦ μ))
      (freeIncrementCoordinateLaw_map_split hs ht)
  rw [← h.map_eq, ← hMap, Measure.map_map h.measurable hF]
  rfl

private theorem freeHalfIncrementLaw_coord_tail {t R c : ℝ} (ht : 0 < t) (hR : 0 < R)
    {M : ℝ≥0∞} (hTail : ∀ A : ℝ, 0 ≤ A →
      wiener {w | A ≤ ‖w‖} ≤ M * ENNReal.ofReal (Real.exp (-c * A^2))) (j : Fin 3) :
    freeHalfIncrementLaw t {w | R/2 ≤ ‖w j‖} ≤ M * ENNReal.ofReal (Real.exp (-c*R^2/(8*t))) := by
  let a := Real.sqrt (2*t)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hA : MeasurableSet {w : C(Time, ℝ) | R/2 ≤ ‖w‖} := measurableSet_le measurable_const measurable_norm
  have he := (measurePreserving_eval (fun _ : Fin 3 ↦ freeIncrementCoordinateLaw t) j).measure_preimage
    hA.nullMeasurableSet
  change freeHalfIncrementLaw t {w | R/2 ≤ ‖w j‖} = freeIncrementCoordinateLaw t {w | R/2 ≤ ‖w‖} at he
  rw [he, freeIncrementCoordinateLaw, Measure.map_apply (show Measurable (fun w : C(Time, ℝ) ↦ a • w) from by
    unfold a; fun_prop) hA]
  have hsub : (fun w : C(Time, ℝ) ↦ a • w) ⁻¹' {w | R/2 ≤ ‖w‖} ⊆ {w | R/(2*a) ≤ ‖w‖} := by
    intro w hw
    change R/2 ≤ ‖a • w‖ at hw
    rw [norm_smul, Real.norm_of_nonneg ha.le] at hw
    change R/(2*a) ≤ ‖w‖
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hEq : -c * (R/(2*a))^2 = -c * R^2 / (8*t) := by
    rw [div_pow, mul_pow, show a^2 = 2*t from Real.sq_sqrt (by positivity)]
    ring
  rw [← hEq]
  exact (measure_mono hsub).trans (hTail _ (by positivity))

theorem freeHalfIncrementLaw_pathCoverCount_tail_one {t R c : ℝ} (ht : 0 < t) (hR : 0 < R)
    {M : ℝ≥0∞} (hTail : ∀ A : ℝ, 0 ≤ A →
      wiener {w | A ≤ ‖w‖} ≤ M * ENNReal.ofReal (Real.exp (-c * A^2))) :
    freeHalfIncrementLaw t {w | 1 < pathCoverCount R hR w} ≤
      3 * M * ENNReal.ofReal (Real.exp (-c*R^2/(8*t))) := by
  have hSub : {w | 1 < pathCoverCount R hR w} ⊆ ⋃ j : Fin 3, {w | R/2 ≤ ‖w j‖} := by
    intro w hw
    by_contra h
    have hw' (j : Fin 3) : ‖w j‖ ≤ R/2 := by
      apply le_of_not_ge
      exact fun hj ↦ h (mem_iUnion.mpr ⟨j, hj⟩)
    exact (not_lt_of_ge (pathCoverCount_le_one_of_norm_le hR w hw')) hw
  calc
    _ ≤ freeHalfIncrementLaw t (⋃ j : Fin 3, {w | R/2 ≤ ‖w j‖}) := measure_mono hSub
    _ ≤ ∑' j : Fin 3, freeHalfIncrementLaw t {w | R/2 ≤ ‖w j‖} := measure_iUnion_le _
    _ ≤ ∑' _ : Fin 3, M * ENNReal.ofReal (Real.exp (-c*R^2/(8*t))) :=
      ENNReal.tsum_le_tsum (freeHalfIncrementLaw_coord_tail ht hR hTail)
    _ = _ := by simp [tsum_fintype, ← mul_assoc]

theorem freeHalfIncrementLaw_pathCoverCount_tail_add {s t R : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hR : 0 < R) (k l : ℕ) :
    freeHalfIncrementLaw (s+t) {w | k+l < pathCoverCount R hR w} ≤
      freeHalfIncrementLaw s {w | k < pathCoverCount R hR w} +
      freeHalfIncrementLaw t {w | l < pathCoverCount R hR w} := by
  let u := splitTime s t hs ht
  let U := splitIncrementPath u
  let A := {w | k < pathCoverCount R hR w}
  let B := {w | l < pathCoverCount R hR w}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_pathCoverCount hR)
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_pathCoverCount hR)
  have hU := measurePreserving_splitIncrementPath hs ht
  have hSub : {w | k+l < pathCoverCount R hR w} ⊆ U ⁻¹' (A ×ˢ univ ∪ univ ×ˢ B) := by
    intro w hw
    have h := pathCoverCount_split_le hR w u (splitTime_pos s t hs ht) (splitTime_lt_one s t hs ht)
    change k+l < pathCoverCount R hR w at hw
    simp only [mem_preimage, mem_union, mem_prod, mem_univ, and_true, true_and, A, B, mem_ofPred_eq]
    change pathCoverCount R hR w ≤ pathCoverCount R hR (U w).1 + pathCoverCount R hR (U w).2 at h
    omega
  calc
    _ ≤ freeHalfIncrementLaw (s+t) (U ⁻¹' (A ×ˢ univ ∪ univ ×ˢ B)) := measure_mono hSub
    _ = ((freeHalfIncrementLaw s).prod (freeHalfIncrementLaw t)) (A ×ˢ univ ∪ univ ×ˢ B) :=
      hU.measure_preimage ((hA.prod MeasurableSet.univ).union
        (MeasurableSet.univ.prod hB)).nullMeasurableSet
    _ ≤ ((freeHalfIncrementLaw s).prod (freeHalfIncrementLaw t)) (A ×ˢ univ) +
      ((freeHalfIncrementLaw s).prod (freeHalfIncrementLaw t)) (univ ×ˢ B) := measure_union_le _ _
    _ = _ := by rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]

private theorem freeHalfIncrementLaw_pathCoverCount_tail_blocks {t R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    ∀ k : ℕ, 0 < k → freeHalfIncrementLaw ((k : ℝ)*t) {w | k < pathCoverCount R hR w} ≤
      (k : ℝ≥0∞) * freeHalfIncrementLaw t {w | 1 < pathCoverCount R hR w} := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hp : 0 < (k : ℝ)*t := mul_pos (by exact_mod_cast hk) ht
    have h := (freeHalfIncrementLaw_pathCoverCount_tail_add hp ht hR k 1).trans
      (add_le_add_left ih (freeHalfIncrementLaw t {w | 1 < pathCoverCount R hR w}))
    have he : (k : ℝ)*t + t = (↑(k+1) : ℝ)*t := by push_cast; ring
    rw [he] at h
    calc
      _ ≤ (k:ℝ≥0∞) * freeHalfIncrementLaw t {w | 1 < pathCoverCount R hR w} +
        freeHalfIncrementLaw t {w | 1 < pathCoverCount R hR w} := h
      _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Tail for the minimal cover. The factor \(k\) comes from a union bound
over \(k\) fixed short pieces of the path. -/
theorem freeHalfIncrementLaw_pathCoverCount_tail {t R c : ℝ} (ht : 0 < t) (hR : 0 < R) (k : ℕ)
    (hk : 0 < k) {M : ℝ≥0∞} (hTail : ∀ A : ℝ, 0 ≤ A →
      wiener {w | A ≤ ‖w‖} ≤ M * ENNReal.ofReal (Real.exp (-c * A^2))) :
    freeHalfIncrementLaw t {w | k < pathCoverCount R hR w} ≤
      (k : ℝ≥0∞) * (3 * M) * ENNReal.ofReal (Real.exp (-c*R^2*k/(8*t))) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hτ := div_pos ht hk'
  have h := freeHalfIncrementLaw_pathCoverCount_tail_blocks hτ hR k hk
  rw [mul_div_cancel₀ t hk'.ne'] at h
  refine h.trans ((mul_le_mul_right (freeHalfIncrementLaw_pathCoverCount_tail_one hτ hR hTail) _).trans_eq ?_)
  rw [← mul_assoc]
  congr 3
  field_simp

end
end BoseEinstein
