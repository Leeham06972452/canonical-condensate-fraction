import BoseEinstein.CanonicalVacancyPathTests

/-!
# Measurability of the continuous-time vacancy tests
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Topology

noncomputable section

private theorem continuous_openChainStep {X : Type*} [TopologicalSpace X] {n : ℕ} (i : Fin n) :
    Continuous (fun p : X × (Fin n → X) ↦ openChainStep p.1 p.2 i) := by
  have h (j : Fin (n + 1)) :
      Continuous (fun p : X × (Fin n → X) ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ X) p.1 p.2 j) := by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simpa only [Fin.cons_zero] using (continuous_fst : Continuous (Prod.fst : X × (Fin n → X) → X))
    · simpa only [Fin.cons_succ, Function.comp_def] using (continuous_apply j).comp
        (continuous_snd : Continuous (Prod.snd : X × (Fin n → X) → Fin n → X))
  exact (h i.castSucc).prodMk ((continuous_apply i).comp continuous_snd)

set_option maxHeartbeats 850000 in
theorem isClosed_torusCloseChainRegion (L : SideLength) (z : Torus L) (a R r₀ : ℝ) (n : ℕ) :
    IsClosed (torusCloseChainRegion L z a R r₀ n) := by
  let P := Torus L × (Fin n → Torus L)
  let d (p : Torus L × Torus L) := torusDistance L p.1 p.2
  let S₁ := {p : P | d (z, p.1) ≤ r₀}
  let S₂ (i : Fin n) := {p : P | a ≤ d (openChainStep p.1 p.2 i) ∧ d (openChainStep p.1 p.2 i) ≤ a + R}
  let c (i : Fin n) (p : P) := d (openChainStep p.1 p.2 i) - a
  let S₃ := {p : P | (∑ i, c i p) ≤ R}
  have hd : Continuous d := BoseEinstein.continuous_torusDistance L
  have hF : Continuous (fun p : P ↦ (z, p.1)) := continuous_const.prodMk continuous_fst
  have hC (i : Fin n) : Continuous (fun p : P ↦ d (openChainStep p.1 p.2 i)) :=
    hd.comp (continuous_openChainStep i)
  have h₁ : IsClosed S₁ := isClosed_le (hd.comp hF) continuous_const
  have h₂ (i : Fin n) : IsClosed (S₂ i) :=
    (isClosed_le continuous_const (hC i)).inter (isClosed_le (hC i) continuous_const)
  have h₃ : IsClosed S₃ := isClosed_le (continuous_finsetSum _ (fun i _ ↦ (hC i).sub continuous_const))
    continuous_const
  have hEq : torusCloseChainRegion L z a R r₀ n = S₁ ∩ ((⋂ i, S₂ i) ∩ S₃) := by
    ext p
    simp only [torusCloseChainRegion, closeChainSet, torusChainExcess, torusChainLink, mem_ofPred_eq,
      mem_inter_iff, mem_iInter, S₁, S₂, S₃, c, d]
    rfl
  rw [hEq]
  exact h₁.inter ((isClosed_iInter h₂).inter h₃)

set_option maxHeartbeats 1500000 in
/-- Existence of a close chain at some time is a closed path event. -/
theorem isClosed_canonicalCloseChainDuring (b : Box) (z : Torus b.side) (a R r₀ : ℝ) (n : ℕ) :
    IsClosed (canonicalCloseChainDuring b z a R r₀ n) := by
  let Ω := ConfigurationPath b.particles b.side
  let S := torusCloseChainRegion b.side z a R r₀ n
  let F (e : Fin (n + 1) ↪ Fin b.particles) (p : Ω × Time) :=
    (p.1 p.2 (e 0), fun i : Fin n ↦ p.1 p.2 (e i.succ))
  have hEval (i : Fin b.particles) : Continuous (fun p : Ω × Time ↦ p.1 p.2 i) :=
    (continuous_apply i).comp continuous_eval
  have hF (e : Fin (n + 1) ↪ Fin b.particles) : Continuous (F e) :=
    (hEval (e 0)).prodMk (continuous_pi (fun i ↦ hEval (e i.succ)))
  have hS := isClosed_torusCloseChainRegion b.side z a R r₀ n
  have hEq : canonicalCloseChainDuring b z a R r₀ n = ⋃ e, Prod.fst '' (F e ⁻¹' S) := by
    ext ω
    constructor
    · intro h
      obtain ⟨u, hu⟩ := mem_iUnion.mp h
      obtain ⟨e, he⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨e, ⟨(ω, u), he, rfl⟩⟩
    · intro h
      obtain ⟨e, p, hp, hp'⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨p.2, mem_iUnion.mpr ⟨e, hp' ▸ hp⟩⟩
  rw [hEq]
  exact isClosed_iUnion_of_finite (fun e ↦ isClosedMap_fst_of_compactSpace _ (hS.preimage (hF e)))

theorem measurableSet_canonicalOrderedPathEvent (b : Box) (k : ℕ)
    {S : Set (ConfigurationPath k b.side)} (hS : MeasurableSet S) :
    MeasurableSet (canonicalOrderedPathEvent b k S) := by
  apply MeasurableSet.iUnion
  intro e
  exact hS.preimage (continuous_restrictConfigurationPath b e).measurable

set_option maxHeartbeats 950000 in
theorem measurableSet_vacancyPathDefects (b : Box) (z : Torus b.side) (a r gap : ℝ)
    (m : ℕ) (δ : ℝ → ℝ) (i : Fin 5) : MeasurableSet (vacancyPathDefects b z a r gap m δ i) := by
  let R := (m + 12 : ℝ) * a
  fin_cases i
  · exact (isClosed_canonicalCloseChainDuring b z a (6 * a) (3 * a) m).measurableSet
  · apply measurableSet_canonicalOrderedPathEvent b 1
    exact (pathVisitsBall_isClosed b.side (5 * R) z (0 : Fin 1)).measurableSet.inter
      (measurableSet_lt measurable_const (intervalDiameter_continuous b.side 0 1).measurable)
  · apply measurableSet_canonicalOrderedPathEvent b 1
    exact (pathVisitsBall_isClosed b.side (5 * R) z (0 : Fin 1)).measurableSet.inter
      (isClosed_singletonPathModulus b.side δ).measurableSet.compl
  · exact measurableSet_canonicalOrderedPathEvent b 1 (pathVisitsBall_isClosed b.side r z (0 : Fin 1)).measurableSet
  · exact measurableSet_canonicalOrderedPathEvent b 2
      (measurableSet_confinedPairSmallPositiveClearance b.side z a (6 * R) gap)

end
end BoseEinstein
