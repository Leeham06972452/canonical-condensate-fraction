import OAI.Analysis.HardSphere.Bridges.PrefixMap

/-!
# A measurable covering count for a continuous path

Centres can be chosen on the path. The minimum number of centres
is finite by compactness and its sublevel sets are closed.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

def incrementValue (ω : Fin 3 → C(Time, ℝ)) (u : Time) : Fin 3 → ℝ :=
  fun j ↦ ω j u

theorem continuous_incrementValue : Continuous (fun p : (Fin 3 → C(Time, ℝ)) × Time ↦
    incrementValue p.1 p.2) := by
  unfold incrementValue
  fun_prop

def pathCovered (R : ℝ) (ω : Fin 3 → C(Time, ℝ)) {n : ℕ} (centres : Fin n → Time) : Prop :=
  ∀ u : Time, ∃ i : Fin n, dist (incrementValue ω u) (incrementValue ω (centres i)) ≤ R

private theorem exists_pathCovered {R : ℝ} (hR : 0 < R) (ω : Fin 3 → C(Time, ℝ)) :
    ∃ n, ∃ centres : Fin n → Time, pathCovered R ω centres := by
  classical
  let f := incrementValue ω
  have hf : Continuous f := continuous_incrementValue.comp (continuous_const.prodMk continuous_id)
  let U (u : Time) := f ⁻¹' Metric.ball (f u) R
  have hU : ∀ u : Time, IsOpen (U u) := fun u ↦ Metric.isOpen_ball.preimage hf
  have hCover : (univ : Set Time) ⊆ ⋃ u : Time, U u := fun u _ ↦ mem_iUnion.mpr ⟨u, by
    simp only [U, mem_preimage, Metric.mem_ball, dist_self, hR]⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hCover
  let e := s.equivFin.symm
  refine ⟨s.card, fun i ↦ (e i).val, fun u ↦ ?_⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hs (mem_univ u))
  obtain ⟨haS, huA⟩ := mem_iUnion.mp ha
  let i := e.symm ⟨a, haS⟩
  refine ⟨i, ?_⟩
  have h : (e i).val = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, haS⟩)
  change dist (f u) (f (e i).val) ≤ R
  rw [h]
  exact (show dist _ _ < R from huA).le

/-- The minimum number of radius-\(R\) closed balls centred on the path
that cover its image, with the product supremum metric on coordinates. -/
def pathCoverCount (R : ℝ) (hR : 0 < R) (ω : Fin 3 → C(Time, ℝ)) : ℕ := by
  classical
  exact Nat.find (exists_pathCovered hR ω)

theorem pathCoverCount_spec {R : ℝ} (hR : 0 < R) (ω : Fin 3 → C(Time, ℝ)) :
    ∃ centres : Fin (pathCoverCount R hR ω) → Time, pathCovered R ω centres := by
  classical
  exact Nat.find_spec (exists_pathCovered hR ω)

theorem pathCoverCount_le_iff {R : ℝ} (hR : 0 < R) (ω : Fin 3 → C(Time, ℝ)) (n : ℕ) :
    pathCoverCount R hR ω ≤ n ↔ ∃ centres : Fin n → Time, pathCovered R ω centres := by
  classical
  constructor
  · intro hn
    obtain ⟨c, hc⟩ := pathCoverCount_spec hR ω
    let c' (i : Fin n) := if hi : i.val < pathCoverCount R hR ω then c ⟨i.val, hi⟩ else 0
    refine ⟨c', fun u ↦ ?_⟩
    obtain ⟨i, hi⟩ := hc u
    exact ⟨⟨i.val, i.isLt.trans_le hn⟩, by simpa only [c', dite_eq_left i.isLt, Fin.eta] using hi⟩
  · exact Nat.find_min' (exists_pathCovered hR ω)

private theorem pathCovered_isClosed (R : ℝ) (n : ℕ) :
    IsClosed {p : (Fin 3 → C(Time, ℝ)) × (Fin n → Time) | pathCovered R p.1 p.2} := by
  let F := (Fin 3 → C(Time, ℝ)) × (Fin n → Time)
  have h₁ (u : Time) : Continuous (fun p : F ↦ incrementValue p.1 u) :=
    continuous_incrementValue.comp (continuous_fst.prodMk continuous_const)
  have h₂ (i : Fin n) : Continuous (fun p : F ↦ incrementValue p.1 (p.2 i)) :=
    continuous_incrementValue.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have h : {p : F | pathCovered R p.1 p.2} =
      ⋂ u : Time, ⋃ i : Fin n, {p : F | dist (incrementValue p.1 u) (incrementValue p.1 (p.2 i)) ≤ R} := by
    ext p
    simp [pathCovered]
  rw [h]
  exact isClosed_iInter (fun u ↦ isClosed_iUnion_of_finite fun i ↦ isClosed_le ((h₁ u).dist (h₂ i)) continuous_const)

theorem pathCoverCount_isClosed_le {R : ℝ} (hR : 0 < R) (n : ℕ) :
    IsClosed {ω | pathCoverCount R hR ω ≤ n} := by
  have h := isClosedMap_fst_of_compactSpace _ (pathCovered_isClosed R n)
  convert h using 1
  ext ω
  simp only [mem_ofPred_eq, mem_image, Prod.exists]
  rw [pathCoverCount_le_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨ω, c, hc, rfl⟩
  · rintro ⟨ω', c, hc, rfl⟩
    exact ⟨c, hc⟩

theorem measurable_pathCoverCount {R : ℝ} (hR : 0 < R) :
    Measurable (pathCoverCount R hR) := by
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
    have hs : pathCoverCount R hR ⁻¹' {0} = {ω | pathCoverCount R hR ω ≤ 0} := by
      ext ω
      simp
    rw [hs]
    exact (pathCoverCount_isClosed_le hR 0).measurableSet
  | succ n =>
    have hs : pathCoverCount R hR ⁻¹' {n+1} =
        {ω | pathCoverCount R hR ω ≤ n+1} \ {ω | pathCoverCount R hR ω ≤ n} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
      omega
    rw [hs]
    exact (pathCoverCount_isClosed_le hR (n+1)).measurableSet.diff
      (pathCoverCount_isClosed_le hR n).measurableSet

theorem pathCoverCount_le_one_of_norm_le {R : ℝ} (hR : 0 < R) (ω : Fin 3 → C(Time, ℝ))
    (hω : ∀ j, ‖ω j‖ ≤ R/2) : pathCoverCount R hR ω ≤ 1 := by
  apply (pathCoverCount_le_iff hR ω 1).mpr
  refine ⟨fun _ ↦ 0, fun u ↦ ⟨0, (dist_pi_le_iff hR.le).mpr (fun j ↦ ?_)⟩⟩
  change dist (ω j u) (ω j 0) ≤ R
  calc
    _ ≤ dist (ω j u) 0 + dist 0 (ω j 0) := dist_triangle _ _ _
    _ ≤ R/2 + R/2 := by
      rw [dist_zero_right, dist_zero_left]
      exact add_le_add ((ContinuousMap.norm_coe_le_norm _ _).trans (hω j))
        ((ContinuousMap.norm_coe_le_norm _ _).trans (hω j))
    _ = _ := by ring

/-- The two pieces of an increment path at a deterministic time. The
suffix is translated to its own start. -/
def splitIncrementPath (u : Time) (ω : Fin 3 → C(Time, ℝ)) :
    (Fin 3 → C(Time, ℝ)) × (Fin 3 → C(Time, ℝ)) :=
  (fun j ↦ prefixMap u (ω j), fun j ↦ suffixMap u (ω j))

theorem continuous_splitIncrementPath (u : Time) : Continuous (splitIncrementPath u) := by
  unfold splitIncrementPath
  fun_prop

private theorem exists_prefixTime_of_le (u q : Time) (hu : 0 < (u : ℝ)) (hq : q ≤ u) :
    ∃ z : Time, prefixTime u z = q := by
  refine ⟨⟨(q : ℝ)/(u : ℝ), div_nonneg q.property.1 hu.le, (div_le_one hu).mpr hq⟩, ?_⟩
  apply Subtype.ext
  change (u : ℝ) * ((q : ℝ) / (u : ℝ)) = (q : ℝ)
  exact mul_div_cancel₀ _ hu.ne'

private theorem exists_suffixTime_of_le (u q : Time) (hu : (u : ℝ) < 1) (hq : u ≤ q) :
    ∃ z : Time, suffixTime u z = q := by
  have hp := sub_pos.mpr hu
  refine ⟨⟨((q : ℝ) - (u : ℝ))/(1 - (u : ℝ)), div_nonneg (sub_nonneg.mpr hq) hp.le,
    (div_le_one hp).mpr (by linarith [q.property.2])⟩, ?_⟩
  apply Subtype.ext
  change (u : ℝ) + (1 - (u : ℝ)) * (((q : ℝ) - (u : ℝ)) / (1 - (u : ℝ))) = (q : ℝ)
  rw [mul_div_cancel₀ _ hp.ne']
  ring

theorem pathCoverCount_split_le {R : ℝ} (hR : 0 < R) (ω : Fin 3 → C(Time, ℝ))
    (u : Time) (hu : 0 < (u : ℝ)) (hu' : (u : ℝ) < 1) :
    pathCoverCount R hR ω ≤
      pathCoverCount R hR (splitIncrementPath u ω).1 + pathCoverCount R hR (splitIncrementPath u ω).2 := by
  obtain ⟨a, ha⟩ := pathCoverCount_spec hR (splitIncrementPath u ω).1
  obtain ⟨b, hb⟩ := pathCoverCount_spec hR (splitIncrementPath u ω).2
  apply (pathCoverCount_le_iff hR ω _).mpr
  refine ⟨Fin.addCases (prefixTime u ∘ a) (suffixTime u ∘ b), fun q ↦ ?_⟩
  rcases le_total q u with hq | hq
  · obtain ⟨z, rfl⟩ := exists_prefixTime_of_le u q hu hq
    obtain ⟨i, hi⟩ := ha z
    refine ⟨Fin.castAdd _ i, ?_⟩
    change dist (incrementValue ω (prefixTime u z))
      (incrementValue ω (Fin.addCases (prefixTime u ∘ a) (suffixTime u ∘ b) (Fin.castAdd _ i))) ≤ R
    rw [Fin.addCases_left]
    exact hi
  · obtain ⟨z, rfl⟩ := exists_suffixTime_of_le u q hu' hq
    obtain ⟨i, hi⟩ := hb z
    refine ⟨Fin.natAdd _ i, ?_⟩
    change dist (incrementValue ω (suffixTime u z))
      (incrementValue ω (Fin.addCases (prefixTime u ∘ a) (suffixTime u ∘ b) (Fin.natAdd _ i))) ≤ R
    rw [Fin.addCases_right]
    change dist (incrementValue ω (suffixTime u z)) (incrementValue ω (suffixTime u (b i))) ≤ R
    have h := (dist_pi_le_iff hR.le).mp hi
    apply (dist_pi_le_iff hR.le).mpr
    intro j
    simpa only [incrementValue, splitIncrementPath, suffixMap_apply, dist_sub_right] using h j

end
end BoseEinstein
