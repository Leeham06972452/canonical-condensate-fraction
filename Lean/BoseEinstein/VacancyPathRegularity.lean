import BoseEinstein.CanonicalVacancyPathTests
import BoseEinstein.VacancyGroupExterior

/-!
# Constructing the regular group from the local path tests
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Topology

noncomputable section

private def singletonLabelEmbedding (b : Box) (i : Fin b.particles) : Fin 1 ↪ Fin b.particles :=
  ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩

private def pairLabelEmbedding (b : Box) {i j : Fin b.particles} (h : i ≠ j) :
    Fin 2 ↪ Fin b.particles where
  toFun := ![i, j]
  inj' := by
    intro u v huv
    fin_cases u <;> fin_cases v
    · rfl
    · exact (h huv).elim
    · exact (h huv.symm).elim
    · rfl

private theorem intervalTime_zero_one_eq (u : Time) : intervalTime 0 1 u = u := by
  apply Subtype.ext
  change (1 - (u : ℝ)) * 0 + (u : ℝ) * 1 = (u : ℝ)
  ring

private theorem torusDistance_singletonLabel_le_diameter (b : Box)
    (ω : ConfigurationPath b.particles b.side) (i : Fin b.particles) (u v : Time) :
    torusDistance b.side (ω u i) (ω v i) ≤
      intervalDiameter 0 1 (restrictConfigurationPath b (singletonLabelEmbedding b i) ω) := by
  have h := intervalDistance_le (a := (0 : Time)) (b := (1 : Time)) (s := u) (q := v)
    (restrictConfigurationPath b (singletonLabelEmbedding b i) ω)
  rw [intervalTime_zero_one_eq, intervalTime_zero_one_eq] at h
  exact h

private theorem staysAllowed_clearance (b : Box) (a : ℝ) {ω : ConfigurationPath b.particles b.side}
    (hω : ω ∈ staysAllowed b.particles b.side a) (s : Time)
    {i j : Fin b.particles} (hij : i ≠ j) :
    a < torusDistance b.side (ω s i) (ω s j) := by
  have h : ω s ∈ allowed b.particles b.side a := hω (mem_range_self _)
  rcases lt_or_gt_of_ne hij with ht | ht
  · exact h _ _ ht
  · rw [torusDistance_comm]
    exact h _ _ ht

set_option maxHeartbeats 1350000 in
private theorem no_radial_chain_of_canonicalCloseChain_absent (b : Box) (z : Torus b.side) {a : ℝ}
    {ω : ConfigurationPath b.particles b.side} (hω : ω ∈ staysAllowed b.particles b.side a)
    {m k : ℕ} (I : Fin k ↪ Fin b.particles)
    (hNo : ω ∉ canonicalCloseChainDuring b z a (6 * a) (3 * a) m)
    (s : Time) (p : Fin (m + 1) → Fin k) (hp : Function.Injective p)
    (hStart : torusDistance b.side z (ω s (I (p 0))) ≤ 3 * a)
    (hCost : clearancePathCost (hardSphereRadialCost b.side a (fun i ↦ ω s (I i))) p ≤ 3 * a) :
    False := by
  let X (i : Fin (m + 1)) := ω s (I (p i))
  let e : Fin (m + 1) ↪ Fin b.particles := ⟨I ∘ p, I.injective.comp hp⟩
  let P : Torus b.side × (Fin m → Torus b.side) := (X 0, fun i ↦ X i.succ)
  have hStep (j : Fin m) :
      openChainStep P.1 P.2 j = (X j.castSucc, X j.succ) := by
    have hCons (i : Fin (m + 1)) : Fin.cons (α := fun _ : Fin (m + 1) ↦ Torus b.side) (X 0)
        (fun i ↦ X i.succ) i = X i := by
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · rw [Fin.cons_zero]
      · rw [Fin.cons_succ]
    unfold openChainStep
    rw [show P.1 = X 0 from rfl, show P.2 = (fun i ↦ X i.succ) from rfl, hCons]
  have hSep (j : Fin m) : a ≤ torusDistance b.side (X j.castSucc) (X j.succ) := by
    have hj : j.castSucc < j.succ := Fin.castSucc_lt_succ
    exact (staysAllowed_clearance b a hω s (fun h ↦ hj.ne (e.injective h))).le
  have hC (j : Fin m) :
      hardSphereRadialCost b.side a (fun i ↦ ω s (I i)) (p j.castSucc) (p j.succ) =
        torusChainExcess b.side a (openChainStep P.1 P.2 j) / 2 := by
    rw [hStep]
    change max 0 ((torusDistance b.side (X j.castSucc) (X j.succ) - a) / 2) = _
    exact max_eq_right (div_nonneg (sub_nonneg.mpr (hSep j)) (by norm_num))
  have hC' : (∑ j, torusChainExcess b.side a (openChainStep P.1 P.2 j)) ≤ 6 * a := by
    rw [clearancePathCost] at hCost
    simp_rw [hC, ← Finset.sum_div] at hCost
    linarith
  have hLink (j : Fin m) : openChainStep P.1 P.2 j ∈ torusChainLink b.side a (6 * a) := by
    have hOne : torusChainExcess b.side a (openChainStep P.1 P.2 j) ≤
        ∑ i, torusChainExcess b.side a (openChainStep P.1 P.2 i) :=
      Finset.single_le_sum (f := fun i ↦ torusChainExcess b.side a (openChainStep P.1 P.2 i))
        (fun i _ ↦ by rw [hStep]; exact sub_nonneg.mpr (hSep i)) (Finset.mem_univ j)
    have hUpper := hOne.trans hC'
    rw [hStep] at hUpper
    change torusDistance b.side (X j.castSucc) (X j.succ) - a ≤ 6 * a at hUpper
    rw [hStep]
    exact ⟨hSep j, by linarith⟩
  have hRegion : P ∈ torusCloseChainRegion b.side z a (6 * a) (3 * a) m := ⟨hStart, hLink, hC'⟩
  exact hNo (mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨e, hRegion⟩⟩)

set_option maxHeartbeats 1900000 in
/-- Paths starting in the group ball give a regular witness when the
local defects are absent. Paths starting outside remain far enough away,
with the same strict clearance margin between the group and exterior. -/
theorem regularVacancyGroup_of_canonicalVacancyPathDefects_compl
    (b : Box) (z : Torus b.side) {a r gap : ℝ} (ha : 0 < a) (hGap : gap ≤ a)
    (m : ℕ) (δ : ℝ → ℝ) {ω : ConfigurationPath b.particles b.side}
    (hω : ω ∈ staysAllowed b.particles b.side a)
    (hGood : ω ∉ ⋃ i, vacancyPathDefects b z a r gap m δ i)
    (hCut : ∀ i, 3 * a ≤ torusDistance b.side z (ω 0 i) ∧ 3 * a ≤ torusDistance b.side z (ω 1 i))
    {k l : ℕ} (I : Fin k ↪ Fin b.particles) (J : Fin l ↪ Fin b.particles)
    (hI : ∀ i, torusDistance b.side z (ω 0 (I i)) ≤ 2 * ((m + 12 : ℝ) * a))
    (hJ : ∀ j, 2 * ((m + 12 : ℝ) * a) < torusDistance b.side z (ω 0 (J j))) :
    let R := (m + 12 : ℝ) * a
    let X := restrictConfigurationPath b I ω
    let Y := restrictConfigurationPath b J ω
    RegularVacancyGroup a r (3 * R) gap m δ z X ∧
      (∀ s j, ((m : ℝ) + 14) * a ≤ torusDistance b.side z (Y s j)) ∧
      (∀ s i j, a + gap ≤ torusDistance b.side (X s i) (Y s j)) := by
  intro R X Y
  have hR : 0 < R := mul_pos (by positivity) ha
  let visit (i : Fin b.particles) := ∃ s : Time, torusDistance b.side z (ω s i) ≤ 5 * R
  have hD (i : Fin b.particles) (hi : visit i) (s u : Time) : torusDistance b.side (ω s i) (ω u i) ≤ R / 4 := by
    let η := restrictConfigurationPath b (singletonLabelEmbedding b i) ω
    have hVisit : pathVisitsBall b.side (5 * R) z 0 η := by
      obtain ⟨u, hu⟩ := hi
      refine ⟨u, ?_⟩
      change OAI.HardSphere.torusDistance b.side (ω u i) z ≤ 5 * R
      rw [OAI.HardSphere.torusDistance_comm]
      exact hu
    have hDia : intervalDiameter 0 1 η ≤ R / 4 := by
      apply le_of_not_gt
      intro h
      exact hGood (mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨singletonLabelEmbedding b i, ⟨hVisit, h⟩⟩⟩)
    exact (torusDistance_singletonLabel_le_diameter b ω i s u).trans hDia
  have hNear (i : Fin b.particles) (s : Time) : r ≤ torusDistance b.side z (ω s i) := by
    by_contra hn
    have hV : pathVisitsBall b.side r z 0 (restrictConfigurationPath b (singletonLabelEmbedding b i) ω) := by
      refine ⟨s, ?_⟩
      change OAI.HardSphere.torusDistance b.side (ω s i) z ≤ r
      rw [OAI.HardSphere.torusDistance_comm]
      exact (lt_of_not_ge hn).le
    exact hGood (mem_iUnion.mpr ⟨3, mem_iUnion.mpr ⟨singletonLabelEmbedding b i, hV⟩⟩)
  have hWithin (i : Fin b.particles) (hi : visit i) (s : Time) : torusDistance b.side z (ω s i) ≤ 6 * R := by
    obtain ⟨u, hu⟩ := hi
    have h := (torusDistance_triangle b.side z (ω u i) (ω s i)).trans
      (add_le_add hu (hD i ⟨u, hu⟩ u s))
    linarith
  have hPair (i j : Fin b.particles) (hij : i ≠ j) (hi : visit i) (hj : visit j) (s : Time) :
      a + gap ≤ torusDistance b.side (ω s i) (ω s j) := by
    by_contra h
    let e := pairLabelEmbedding b hij
    have hP : restrictConfigurationPath b e ω ∈ confinedPairSmallPositiveClearance b.side z a (6 * R) gap := by
      constructor
      · intro u k
        fin_cases k
        · exact hWithin i hi u
        · exact hWithin j hj u
      · change (∀ u, a < torusDistance b.side (ω u i) (ω u j)) ∧
          ∃ u, torusDistance b.side (ω u i) (ω u j) ≤ a + gap
        exact ⟨fun u ↦ staysAllowed_clearance b a hω u hij, s, (lt_of_not_ge h).le⟩
    exact hGood (mem_iUnion.mpr ⟨4, mem_iUnion.mpr ⟨e, hP⟩⟩)
  have hiV (i : Fin k) : visit (I i) := ⟨0, (hI i).trans (by linarith)⟩
  have hiB (i : Fin k) (s : Time) : torusDistance b.side z (X s i) ≤ 3 * R := by
    change torusDistance b.side z (ω s (I i)) ≤ 3 * R
    have h := (torusDistance_triangle b.side z (ω 0 (I i)) (ω s (I i))).trans
      (add_le_add (hI i) (hD (I i) (hiV i) 0 s))
    linarith
  have hFar (j : Fin l) (s : Time) : 7 * R / 4 ≤ torusDistance b.side z (Y s j) := by
    change 7 * R / 4 ≤ torusDistance b.side z (ω s (J j))
    by_cases hj : visit (J j)
    · have h := torusDistance_triangle b.side z (ω s (J j)) (ω 0 (J j))
      linarith [hJ j, hD (J j) hj s 0]
    · have h : 5 * R ≤ torusDistance b.side z (ω s (J j)) :=
        le_of_lt (lt_of_not_ge (fun hs ↦ hj ⟨s, hs⟩))
      linarith
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun s i ↦ ⟨hNear (I i) s, hiB i s⟩,
      fun s i j hij ↦ hPair (I i) (I j) (fun h ↦ hij.ne (I.injective h)) (hiV i) (hiV j) s,
      ⟨fun i ↦ (hCut (I i)).1, fun i ↦ (hCut (I i)).2⟩, ?_, ?_⟩
    · exact no_radial_chain_of_canonicalCloseChain_absent b z hω I (fun h ↦ hGood (mem_iUnion.mpr ⟨0, h⟩))
    · intro ε hε s u hsu i
      let η := restrictConfigurationPath b (singletonLabelEmbedding b (I i)) ω
      have hV : pathVisitsBall b.side (5 * R) z 0 η := by
        refine ⟨0, ?_⟩
        change OAI.HardSphere.torusDistance b.side (ω 0 (I i)) z ≤ 5 * R
        rw [OAI.HardSphere.torusDistance_comm]
        exact (hI i).trans (by linarith)
      have hM : η ∈ singletonPathModulus b.side δ := by
        by_contra h
        exact hGood (mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨singletonLabelEmbedding b (I i), ⟨hV, h⟩⟩⟩)
      exact hM ε hε s u hsu
  · intro s j
    refine le_trans ?_ (hFar j s)
    dsimp only [R]
    nlinarith [mul_nonneg (Nat.cast_nonneg m) ha.le]
  · intro s i j
    by_cases hj : visit (J j)
    · have hij : I i ≠ J j := by
        intro h
        have h' := hJ j
        rw [← h] at h'
        exact h'.not_ge (hI i)
      exact hPair (I i) (J j) hij (hiV i) hj s
    · have hJ' : 5 * R < torusDistance b.side z (ω s (J j)) :=
        lt_of_not_ge (fun h ↦ hj ⟨s, h⟩)
      have h := torusDistance_triangle b.side z (ω s (I i)) (ω s (J j))
      have hR' : a ≤ R := by dsimp only [R]; nlinarith [mul_nonneg (Nat.cast_nonneg m) ha.le]
      have hInner := hiB i s
      change torusDistance b.side z (ω s (I i)) ≤ 3 * R at hInner
      change a + gap ≤ torusDistance b.side (ω s (I i)) (ω s (J j))
      linarith

end
end BoseEinstein
