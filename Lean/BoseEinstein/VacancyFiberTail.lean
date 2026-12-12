import BoseEinstein.VacancyGroupLaw

/-!
# Lower tails on mixtures of product-confined vacancy laws
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Record whether each group leaves its corresponding site vacant. -/
def groupVacancyLabels {I : Type*} {Ω : I → Type*} (U : ∀ i, Set (Ω i)) (x : ∀ i, Ω i) : I → Bool := by
  classical
  exact fun i ↦ decide (x i ∈ U i)

/-- All groups are accepted and the vacancy count does not exceed the cutoff. -/
def groupLowVacancyEvent {I : Type*} [Fintype I] {Ω : I → Type*}
    (A U : ∀ i, Set (Ω i)) (q : ℝ) : Set (∀ i, Ω i) :=
  {x | x ∈ univ.pi A ∧ selectedSiteCount (groupVacancyLabels U x) ≤ q}

private theorem mem_groupVacancyOutcome_iff {I : Type*} {Ω : I → Type*}
    (A U : ∀ i, Set (Ω i)) (x : ∀ i, Ω i) (s : I → Bool) :
    x ∈ groupVacancyOutcome A U s ↔ x ∈ univ.pi A ∧ groupVacancyLabels U x = s := by
  classical
  constructor
  · intro hx
    have h (i : I) := mem_univ_pi.mp hx i
    refine ⟨mem_univ_pi.mpr (fun i ↦ (h i).1), funext (fun i ↦ ?_)⟩
    have hi := (h i).2
    by_cases hU : x i ∈ U i <;> cases hs : s i <;>
      simp [groupVacancyLabels, hU, hs] at hi ⊢
  · rintro ⟨hx, rfl⟩
    apply mem_univ_pi.mpr
    intro i
    refine ⟨mem_univ_pi.mp hx i, ?_⟩
    by_cases hU : x i ∈ U i <;> simp [groupVacancyLabels, hU]

private theorem groupLowVacancyEvent_eq_union {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
    (A U : ∀ i, Set (Ω i)) (q : ℝ) :
    groupLowVacancyEvent A U q = ⋃ s ∈ Finset.univ.filter (fun s : I → Bool ↦ selectedSiteCount s ≤ q),
      groupVacancyOutcome A U s := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hq⟩
    let s := groupVacancyLabels U x
    exact mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩,
      (mem_groupVacancyOutcome_iff A U x s).mpr ⟨hx, rfl⟩⟩
  · intro hx
    obtain ⟨s, hs, hOut⟩ := mem_iUnion₂.mp hx
    obtain ⟨hA, hLabel⟩ := (mem_groupVacancyOutcome_iff A U x s).mp hOut
    exact ⟨hA, hLabel ▸ (Finset.mem_filter.mp hs).2⟩

set_option maxHeartbeats 1000000 in
/-- If the conditional mean is at least M, the unnormalized mass of
accepted outcomes with at most M/4 vacancies is exponentially small. -/
theorem groupLowVacancyEvent_measure_le {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (A U : ∀ i, Set (Ω i)) (hA : ∀ i, MeasurableSet (A i)) (hU : ∀ i, MeasurableSet (U i))
    {M : ℝ} (hM : 0 ≤ M) (hMean : M ≤ ∑ i, groupVacancyProbability (μ i) (A i) (U i)) :
    Measure.pi μ (groupLowVacancyEvent A U (M / 4)) ≤
      ENNReal.ofReal (Real.exp (-M / 4)) * Measure.pi μ (univ.pi A) := by
  let Z := Measure.pi μ (univ.pi A)
  have hZFin : Z ≠ ∞ := measure_ne_top _ _
  by_cases hZ : Z = 0
  · have h₀ := measure_mono (μ := Measure.pi μ)
      (show groupLowVacancyEvent A U (M / 4) ⊆ univ.pi A from fun _ hx ↦ hx.1)
    change _ ≤ ENNReal.ofReal (Real.exp (-M / 4)) * Z
    rw [hZ, mul_zero]
    exact h₀.trans_eq hZ
  have hOne (i : I) : μ i (A i) ≠ 0 := by
    intro hi
    apply hZ
    change Measure.pi μ (univ.pi A) = 0
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hExp : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  have hBound := groupVacancyOutcome_lowCount_le μ A U hA hOne hU (t := 1) (by norm_num) (M / 4)
  dsimp only at hBound
  rw [← groupLowVacancyEvent_eq_union A U (M / 4), one_mul] at hBound
  have hB : (Measure.pi μ (groupLowVacancyEvent A U (M / 4))).toReal / Z.toReal ≤ Real.exp (-M / 4) := by
    refine hBound.trans (Real.exp_le_exp.mpr ?_)
    have h := mul_le_mul_of_nonneg_right hExp (hM.trans hMean)
    linarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZFin)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  exact (div_le_iff₀ (ENNReal.toReal_pos hZ hZFin)).mp hB

set_option maxHeartbeats 1250000 in
/-- The unnormalized vacancy lower-tail bound can be integrated over
arbitrary conditioning data on which the conditional mean is large. -/
theorem measure_groupLowVacancyEvent_mixture_le
    {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I] {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] (ν₀ : Measure X) (μ : ∀ i, Measure (Ω i))
    [∀ i, IsFiniteMeasure (μ i)] (G : Set X) (A U : X → ∀ i, Set (Ω i))
    (hA : ∀ x i, MeasurableSet (A x i)) (hU : ∀ x i, MeasurableSet (U x i))
    {M : ℝ} (hM : 0 ≤ M)
    (hMean : ∀ x ∈ G, M ≤ ∑ i, groupVacancyProbability (μ i) (A x i) (U x i))
    (hAccept : MeasurableSet {p : X × (∀ i, Ω i) | p.1 ∈ G ∧ p.2 ∈ univ.pi (A p.1)})
    (hLow : MeasurableSet {p : X × (∀ i, Ω i) | p.1 ∈ G ∧ p.2 ∈ groupLowVacancyEvent (A p.1) (U p.1) (M / 4)}) :
    (ν₀.prod (Measure.pi μ)) {p : X × (∀ i, Ω i) | p.1 ∈ G ∧
      p.2 ∈ groupLowVacancyEvent (A p.1) (U p.1) (M / 4)} ≤
      ENNReal.ofReal (Real.exp (-M / 4)) *
        (ν₀.prod (Measure.pi μ)) {p : X × (∀ i, Ω i) | p.1 ∈ G ∧ p.2 ∈ univ.pi (A p.1)} := by
  let ν := Measure.pi μ
  let P := {p : X × (∀ i, Ω i) | p.1 ∈ G ∧ p.2 ∈ univ.pi (A p.1)}
  let Q := {p : X × (∀ i, Ω i) | p.1 ∈ G ∧ p.2 ∈ groupLowVacancyEvent (A p.1) (U p.1) (M / 4)}
  let k := ENNReal.ofReal (Real.exp (-M / 4))
  have hP : MeasurableSet P := hAccept
  have hQ : MeasurableSet Q := hLow
  have hPm : Measurable (fun x ↦ ν (Prod.mk x ⁻¹' P)) :=
    measurable_measure_prodMk_left hP
  rw [Measure.prod_apply hQ, Measure.prod_apply hP, ← lintegral_const_mul k hPm]
  apply lintegral_mono
  intro x
  change ν (Prod.mk x ⁻¹' Q) ≤ k * ν (Prod.mk x ⁻¹' P)
  by_cases hx : x ∈ G
  · have hPX : Prod.mk x ⁻¹' P = univ.pi (A x) := by ext y; simp [P, hx]
    have hQX : Prod.mk x ⁻¹' Q = groupLowVacancyEvent (A x) (U x) (M / 4) := by ext y; simp [Q, hx]
    rw [hPX, hQX]
    exact groupLowVacancyEvent_measure_le μ (A x) (U x) (hA x) (hU x) hM (hMean x hx)
  · have hQX : Prod.mk x ⁻¹' Q = ∅ := by ext y; simp [Q, hx]
    rw [hQX, measure_empty]
    exact zero_le

end
end BoseEinstein
