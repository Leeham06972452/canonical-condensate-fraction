import BoseEinstein.VacancyPassedSiteProbability
import BoseEinstein.PinnedPathEndpointSupport

/-!
# The vacancy lower tail on one well-separated set of sites
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- A small vacancy count despite a sufficient number of tested sites. -/
def vacancyLowerTailEvent (b : Box) {I : Type*} [Fintype I] (z : I → Torus b.side)
    (a r gap : ℝ) (m : ℕ) (δ : ℝ → ℝ) (q M : ℝ) :
    Set (LabelledEndpoints b × VacancyGroups.PathPair b) :=
  {p | M ≤ q * (testedVacancySites b z a r gap m δ p).card ∧
    ((vacantPathPairSites b z (2 * a) p.2).card : ℝ) ≤ M / 4}

theorem measurableSet_vacancyLowerTailEvent (b : Box) {I : Type*} [Fintype I] (z : I → Torus b.side)
    (a r gap : ℝ) (m : ℕ) (δ : ℝ → ℝ) (q M : ℝ) :
    MeasurableSet (vacancyLowerTailEvent b z a r gap m δ q M) := by
  let T := LabelledEndpoints b × VacancyGroups.PathPair b
  have hGood : Measurable (fun p : T ↦ ((testedVacancySites b z a r gap m δ p).card : ℝ)) :=
    measurable_card_failedSites _ (fun i ↦ measurableSet_passedVacancyTests b (z i) a r gap m δ)
  have hVac : Measurable (fun ω ↦ ((vacantPathPairSites b z (2 * a) ω).card : ℝ)) :=
    measurable_card_failedSites _ (fun i ↦ measurableSet_vacantPathPair b (2 * a) (z i))
  exact (measurableSet_le measurable_const (hGood.const_mul q)).inter
    (measurableSet_le (hVac.comp measurable_snd) measurable_const)

set_option maxHeartbeats 2900000 in
/-- The event of many tested sites and few vacancies has uniformly
small mass relative to the two admissible pinned branches. -/
theorem exists_uniform_measure_pinned_vacancyLowerTailEvent_le
    (a : {a : ℝ // 0 < a}) {r gap t : ℝ} (hr : 0 < r) (hGap : 0 < gap)
    (hGa : gap ≤ a.val) (ht : 0 < t) (m : ℕ) (δ : ℝ → ℝ) (hδ : ∀ ε > 0, 0 < δ ε) :
    let R := (m + 12 : ℝ) * a.val
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ (b : Box), 1 ≤ b.side.val →
      2 * (3 * R + 3 * a.val) ≤ b.side.val / 2 →
      ∀ (I : Type) [Fintype I] (z : I → Torus b.side),
      (∀ i j, i ≠ j → 10 * R ≤ torusDistance b.side (z i) (z j)) →
      ∀ (σ : Equiv.Perm (Fin b.particles)) (x : LabelledEndpoints b) (M : ℝ), 0 ≤ M →
      let y := (x.1, relabelConfiguration b σ x.2)
      let ν := (interactionPinnedBranchMeasure b (.hardSphere a) t x).prod
        (interactionPinnedBranchMeasure b (.hardSphere a) t y)
      ν (Prod.mk x ⁻¹' vacancyLowerTailEvent b z a.val r gap m δ q M) ≤
        ENNReal.ofReal (Real.exp (-M / 4)) * ν univ := by
  classical
  intro R
  have ha := a.property
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hR : 0 < R := mul_pos (by positivity) ha
  have hRa : 12 * a.val ≤ R := by
    dsimp only [R]
    nlinarith [mul_nonneg hm ha.le]
  obtain ⟨q, hq, hq₁, hSite⟩ := exists_uniform_groupVacancyProbability_of_passedVacancyTests
    ha hr hGap hGa ht m δ hδ
  refine ⟨q, hq, hq₁, ?_⟩
  intro b hb hChart I _ z hSep σ x M hM y ν
  let Ω := VacancyGroups.PathPair b
  let E := Prod.mk x ⁻¹' vacancyLowerTailEvent b z a.val r gap m δ q M
  let Q := {ω : Ω | pathEndpoints b ω.1 = x ∧ pathEndpoints b ω.2 = y}
  let ν₁ (e : LabelledEndpoints b) := interactionPinnedBranchMeasure b (.hardSphere a) t e
  let _ (e : LabelledEndpoints b) : IsFiniteMeasure (ν₁ e) := by
    let _ := isProbabilityMeasure_freePinnedPathLaw b ht e
    change IsFiniteMeasure (interactionPinnedBranchMeasure b (.hardSphere a) t e)
    rw [interactionPinnedBranchMeasure_hardSphere]
    infer_instance
  have hFixed (e : LabelledEndpoints b) : ∀ᵐ ω ∂ν₁ e, pathEndpoints b ω = e := by
    change ∀ᵐ ω ∂interactionPinnedBranchMeasure b (.hardSphere a) t e, pathEndpoints b ω = e
    rw [interactionPinnedBranchMeasure_hardSphere]
    exact Measure.restrict_le_self.absolutelyContinuous.ae_le (freePinnedPathLaw_endpoints_ae b t e)
  have hQ : ∀ᵐ ω ∂ν, ω ∈ Q := by
    change ∀ᵐ ω ∂(ν₁ x).prod (ν₁ y), ω ∈ Q
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν₁ x) (ν := ν₁ y)).ae (hFixed x),
      (Measure.quasiMeasurePreserving_snd (μ := ν₁ x) (ν := ν₁ y)).ae (hFixed y)] with ω h₁ h₂
    exact ⟨h₁, h₂⟩
  have hQE : ν (Q ∩ E) = ν E := ν.measure_inter_eq_of_ae hQ
  change ν E ≤ _
  rw [← hQE]
  obtain ⟨code, hCode, _⟩ := existsUnique_vacancyEndpointAssignment b z R
    (fun i j hij ↦ (by linarith : 4 * R < 10 * R).trans_le (hSep i j hij)) x.1
  let Δ := 3 * R + 4 * a.val
  let G := VacancyGroups.ofEndpointAssignment z Δ code
  have hSepG : G.Separated a.val := VacancyGroups.separated_ofEndpointAssignment z code
    (fun i j hij ↦ (by dsimp only [Δ]; linarith : Δ + Δ + a.val ≤ 10 * R).trans (hSep i j hij))
  let e := VacancyGroups.endpointIndex I
  let idx (i : I) : Fin G.groups := e.symm (some i)
  have hIdx (i : I) : e (idx i) = some i := e.apply_symm_apply _
  have hIdxSites (i : I) : idx i ∈ G.sites :=
    (VacancyGroups.mem_sites_ofEndpointAssignment z Δ code _).mpr (by rw [hIdx]; simp)
  have hIdxCenter (i : I) : G.center (idx i) = z i :=
    VacancyGroups.center_ofEndpointAssignment z Δ code (hIdx i)
  have hNear := VacancyGroups.near_iff_groupIndex_ofEndpointAssignment z Δ R code hCode
  refine G.measure_pinned_lowVacancy_le a ht hSepG x y (Q ∩ E) hM ?_
  intro ω hω
  let S := G.flags (G.split ω)
  let p := G.flagSplit S ω
  let μ := G.pinnedMeasure t x y
  let Good := testedVacancySites b z a.val r gap m δ (x, ω)
  let Vac := vacantPathPairSites b z (2 * a.val) ω
  have hTests : M ≤ q * (Good.card : ℝ) ∧ (Vac.card : ℝ) ≤ M / 4 := hω.1.2
  have hx : pathEndpoints b ω.1 = x := hω.1.1.1
  have hy : pathEndpoints b ω.2 = y := hω.1.1.2
  let P (i : {i // i ∈ S}) := groupVacancyProbability (μ i)
    (G.acceptance a.val S p.1 i) (G.vacancy a.val S p.1 i)
  have hGood (i : I) (hi : i ∈ Good) : ∃ h : idx i ∈ S, q ≤ P ⟨idx i, h⟩ := by
    have hTest : (x, ω) ∈ passedVacancyTests b (z i) a.val r gap m δ :=
      (mem_failedSites_iff _ _ i).mp hi
    have hSiteTest : (x, ω) ∈ passedVacancyTests b (G.center (idx i)) a.val r gap m δ := by
      rw [hIdxCenter]
      exact hTest
    exact hSite b hb hChart G σ x ω (idx i) (hIdxSites i) rfl hω.2 hx hy
      (hNear (idx i) (hIdxSites i)) hSiteTest
  let F (i : Good) : {i // i ∈ S} := ⟨idx i, (hGood i i.property).choose⟩
  have hF : Function.Injective F := by
    intro i j h
    apply Subtype.ext
    exact Option.some.inj (e.symm.injective (congrArg Subtype.val h))
  have hMean : (Good.card : ℝ) * q ≤ G.vacancyMean μ a.val S p.1 := by
    have h := Finset.sum_le_sum_of_injOn (f := fun _ : Good ↦ q) (g := P)
      (s := Finset.univ) (t := Finset.univ) F hF.injOn (Finset.subset_univ _)
      (fun i _ ↦ (hGood i i.property).choose_spec)
      (fun i _ _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    change (Good.card : ℝ) * q ≤ ∑ i : {i // i ∈ S}, P i
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] using h
  let A (i : {i // i ∈ S}) : Set (∀ j : {j // j ∈ S}, G.GroupPair j) :=
    (fun v ↦ v i) ⁻¹' G.vacancy a.val S p.1 i
  let Found := failedSites A p.2
  have hFound : selectedSiteCount (groupVacancyLabels (G.vacancy a.val S p.1) p.2) = (Found.card : ℝ) := by
    change _ = ((failedSites A p.2).card : ℝ)
    rw [cast_card_failedSites]
    unfold selectedSiteCount
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p.2 i ∈ G.vacancy a.val S p.1 i <;> simp [A, groupVacancyLabels, hi]
  have hS : S ⊆ G.sites := G.flags_subset _
  have hExists (i : {i // i ∈ S}) : ∃ j : I, e i.val = some j :=
    Option.ne_none_iff_exists'.mp ((VacancyGroups.mem_sites_ofEndpointAssignment z Δ code _).mp (hS i.property))
  let site (i : {i // i ∈ S}) : I := (hExists i).choose
  have hSiteEq (i : {i // i ∈ S}) : e i.val = some (site i) := (hExists i).choose_spec
  have hSiteInj : Function.Injective site := by
    intro i j h
    apply Subtype.ext
    apply e.injective
    rw [hSiteEq i, hSiteEq j, h]
  have hMap : Set.MapsTo site Found Vac := by
    intro i hi
    have hv : p.2 i ∈ G.vacancy a.val S p.1 i := (mem_failedSites_iff A p.2 i).mp hi
    have hRi : a.val ≤ G.radius i := by
      change a.val ≤ Δ
      dsimp only [Δ]
      linarith
    have hConf (j : Fin G.groups) (hj : j ∈ S) : G.split ω j ∈ G.confinement j :=
      ((G.mem_flags _ j).mp hj).2
    have hVac := G.mem_vacantPathPair_of_groupVacancy hSepG S hS ω i hRi hConf hv
    have hc : G.center i = z (site i) := VacancyGroups.center_ofEndpointAssignment z Δ code (hSiteEq i)
    rw [hc] at hVac
    exact (mem_failedSites_iff _ _ _).mpr hVac
  have hCard : (Found.card : ℝ) ≤ (Vac.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn site hMap hSiteInj.injOn
  change M ≤ G.vacancyMean μ a.val S p.1 ∧
    selectedSiteCount (groupVacancyLabels (G.vacancy a.val S p.1) p.2) ≤ M / 4
  exact ⟨(hTests.1.trans_eq (mul_comm _ _)).trans hMean, (hFound.le.trans hCard).trans hTests.2⟩

set_option maxHeartbeats 1450000 in
/-- For widely separated sites, a color with many tested sites has an
exponentially small canonical probability of producing few vacancies. -/
theorem exists_uniform_measure_canonical_vacancyLowerTailEvent_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {r gap : ℝ} (hr : 0 < r) (hGap : 0 < gap)
    (hGa : gap ≤ a.val) (m : ℕ) (δ : ℝ → ℝ) (hδ : ∀ ε > 0, 0 < δ ε) :
    let R := (m + 12 : ℝ) * a.val
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ (b : Box), 1 ≤ b.side.val →
      2 * (3 * R + 3 * a.val) ≤ b.side.val / 2 →
      0 < interactionPartitionFunction b (.hardSphere a) T →
      ∀ (I : Type) [Fintype I] (z : I → Torus b.side),
      (∀ i j, i ≠ j → 10 * R ≤ torusDistance b.side (z i) (z j)) →
      ∀ M : ℝ, 0 ≤ M →
      canonicalLoopMeasure b (.hardSphere a) T
        (canonicalLoopCutPaths b T ⁻¹' vacancyLowerTailEvent b z a.val r gap m δ q M) ≤
          ENNReal.ofReal (Real.exp (-M / 4)) := by
  intro R
  have ht : 0 < T.val⁻¹ / 2 := div_pos (inv_pos.mpr T.property) (by norm_num)
  obtain ⟨q, hq, hq₁, hFiber⟩ := exists_uniform_measure_pinned_vacancyLowerTailEvent_le
    a hr hGap hGa ht m δ hδ
  refine ⟨q, hq, hq₁, ?_⟩
  intro b hb hChart hZ I _ z hSep M hM
  exact measure_canonicalLoopCutPaths_le_of_pinnedBound b (.hardSphere a) T hZ
    (measurableSet_vacancyLowerTailEvent b z a.val r gap m δ q M) ENNReal.ofReal_ne_top
    (fun σ x ↦ hFiber b hb hChart I z hSep σ x M hM)

end
end BoseEinstein
