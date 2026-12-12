import BoseEinstein.DeletionTransportSubperiodBathGeometry

/-! # Physical phase measures and shared subperiod pins -/

namespace BoseEinstein.MarkedSegment.SubperiodFragment

open Filter MeasureTheory Set
open OAI.HardSphere.GaussianPacking
open OAI.HardSphere.Wiener (Time)
open scoped ENNReal

noncomputable section

private theorem pinTime_injective : Function.Injective pinTime := by
  intro b c h
  cases b <;> cases c
  · rfl
  · have h' := congrArg (fun s : Time ↦ (s : ℝ)) h
    norm_num [pinTime] at h'
  · have h' := congrArg (fun s : Time ↦ (s : ℝ)) h
    norm_num [pinTime] at h'
  · rfl

/-- Each original cut address has a unique physical position under the
permutation endpoint condition of the labelled trajectories. -/
def cutPosition {ι X : Type*} (γ : ι → ℝ → X) (β a : ℝ) (q : SubperiodCutPhase × ι) : X :=
  γ q.2 (match q.1 with
    | .initialAnchor => a
    | .mark => 0
    | .terminalAnchor => β - a)

theorem phase_pin_path_eq_cutPosition {ι X : Type*} (p : SubperiodFragment)
    (γ : ι → ℝ → X) (β a : ℝ) (σ : Equiv.Perm ι) (hJoin : ∀ i, γ i β = γ (σ i) 0)
    (i : ι) (b : Bool) :
    γ i (p.phase β a (pinTime b)) = cutPosition γ β a (p.cutAddress σ i b) := by
  cases p <;> cases b <;> simp [phase, pinTime, cutPosition, cutAddress, cutPhase, hJoin]
  congr 1
  ring

/-- Two pieces representing one original particle-time occurrence have
the same value along the physical canonical trajectories. -/
theorem path_eq_of_sameOccurrence {ι X : Type*} (p q : SubperiodFragment)
    (γ : ι → ℝ → X) (β a : ℝ) (σ : Equiv.Perm ι) (hJoin : ∀ i, γ i β = γ (σ i) 0)
    (i j : ι) (s v : Time) (h : p.sameOccurrence q σ i j s v) :
    γ i (p.phase β a s) = γ j (q.phase β a v) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨b, c, rfl, rfl, hCut⟩
  · rfl
  · rw [phase_pin_path_eq_cutPosition p γ β a σ hJoin, phase_pin_path_eq_cutPosition q γ β a σ hJoin, hCut]

/-- In the same elementary phase fragment, every point of the diagonal
is compared precisely when the original labels differ. -/
theorem overlap_same_iff {ι : Type*} (p : SubperiodFragment) (σ : Equiv.Perm ι)
    {β a : ℝ} (ha : 0 < a) (hShort : 2 * a < β) (i j : ι) (s v : Time) :
    p.overlap p σ β a i j s v ↔ s = v ∧ i ≠ j := by
  have hSame : p.phaseMatch p s v ↔ s = v := by cases p <;> rfl
  rw [overlap, equalPhase_iff_phaseMatch p p ha hShort, hSame]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, fun he ↦ h (Or.inl ⟨rfl, he, rfl⟩)⟩
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rintro (⟨_, he, _⟩ | ⟨b, c, hb, hc, he⟩)
    · exact h he
    · obtain rfl : b = c := pinTime_injective (hb.symm.trans hc)
      exact h (cutAddress_injective p σ b he)

private theorem phaseMatch_different (p q : SubperiodFragment) (h : p ≠ q) :
    ∃ b c, ∀ s v, p.phaseMatch q s v ↔ s = pinTime b ∧ v = pinTime c := by
  cases p <;> cases q
  · exact (h rfl).elim
  · exact ⟨false, false, fun _ _ ↦ Iff.rfl⟩
  · exact ⟨true, true, fun _ _ ↦ Iff.rfl⟩
  · exact ⟨false, false, fun _ _ ↦ Iff.rfl⟩
  · exact (h rfl).elim
  · exact ⟨true, false, fun _ _ ↦ Iff.rfl⟩
  · exact ⟨true, true, fun _ _ ↦ Iff.rfl⟩
  · exact ⟨false, true, fun _ _ ↦ Iff.rfl⟩
  · exact (h rfl).elim

private theorem overlap_different_iff {ι : Type*} {p q : SubperiodFragment} (hne : p ≠ q)
    (σ : Equiv.Perm ι) {β a : ℝ} (ha : 0 < a) (hShort : 2 * a < β) (i j : ι)
    (b c : Bool) (hPhase : ∀ s v, p.phaseMatch q s v ↔ s = pinTime b ∧ v = pinTime c)
    (s v : Time) :
    p.overlap q σ β a i j s v ↔ (s = pinTime b ∧ v = pinTime c) ∧
      p.cutAddress σ i b ≠ q.cutAddress σ j c := by
  rw [overlap, equalPhase_iff_phaseMatch p q ha hShort, hPhase s v]
  constructor
  · rintro ⟨⟨hs, hv⟩, h⟩
    exact ⟨⟨hs, hv⟩, fun he ↦ h (Or.inr ⟨b, c, hs, hv, he⟩)⟩
  · rintro ⟨⟨hs, hv⟩, h⟩
    refine ⟨⟨hs, hv⟩, ?_⟩
    rintro (⟨he, _, _⟩ | ⟨b', c', hs', hv', hPin⟩)
    · exact hne he
    · obtain rfl : b = b' := pinTime_injective (hs.symm.trans hs')
      obtain rfl : c = c' := pinTime_injective (hv.symm.trans hv')
      exact h hPin

/-- The admissible physical overlap is closed, including genuine
endpoint comparisons at the two joints or the period seam. -/
theorem isClosed_overlap {ι : Type*} (p q : SubperiodFragment) (σ : Equiv.Perm ι)
    {β a : ℝ} (ha : 0 < a) (hShort : 2 * a < β) (i j : ι) :
    IsClosed {τ : Time × Time | p.overlap q σ β a i j τ.1 τ.2} := by
  by_cases hSame : p = q
  · subst q
    by_cases hLabel : i = j
    · rw [show {τ : Time × Time | p.overlap p σ β a i j τ.1 τ.2} = ∅ by
        ext τ
        simp [overlap_same_iff p σ ha hShort, hLabel]]
      exact isClosed_empty
    · convert isClosed_eq (continuous_fst : Continuous (Prod.fst : Time × Time → Time))
        continuous_snd using 1
      ext τ
      simp [overlap_same_iff p σ ha hShort, hLabel]
  · obtain ⟨b, c, hPhase⟩ := phaseMatch_different p q hSame
    by_cases hCut : p.cutAddress σ i b = q.cutAddress σ j c
    · rw [show {τ : Time × Time | p.overlap q σ β a i j τ.1 τ.2} = ∅ by
        ext τ
        simp [overlap_different_iff hSame σ ha hShort i j b c hPhase, hCut]]
      exact isClosed_empty
    · convert (isClosed_eq (continuous_fst : Continuous (Prod.fst : Time × Time → Time))
        (continuous_const (y := pinTime b))).inter
          (isClosed_eq continuous_snd (continuous_const (y := pinTime c))) using 1
      ext τ
      simp [overlap_different_iff hSame σ ha hShort i j b c hPhase, hCut]

/-- The simultaneous soft clock has ordinary elapsed-time measure on
the shared phase fragment. Joint comparisons have zero elapsed measure. -/
def phaseLaw {ι : Type*} (p q : SubperiodFragment) (β a : ℝ) (i j : ι) : Measure (Time × Time) := by
  classical
  exact if p = q ∧ i ≠ j then
    ENNReal.ofReal (p.duration β a) • (volume : Measure Time).map (fun s ↦ (s, s))
  else 0

instance {ι : Type*} (p q : SubperiodFragment) (β a : ℝ) (i j : ι) :
    IsFiniteMeasure (p.phaseLaw q β a i j) := by
  classical
  unfold phaseLaw
  split_ifs
  · constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · infer_instance

theorem phaseLaw_ae_overlap_zero {ι : Type*} (p q : SubperiodFragment) (σ : Equiv.Perm ι)
    {β a : ℝ} (ha : 0 < a) (hShort : 2 * a < β) (i j : ι) :
    ∀ᵐ τ ∂p.phaseLaw q β a i j,
      p.overlap q σ β a i j τ.1 τ.2 ∧ p.phase β a τ.1 = q.phase β a τ.2 := by
  classical
  by_cases h : p = q ∧ i ≠ j
  · have hLabel := h.2
    obtain rfl := h.1
    rw [phaseLaw, ite_eq_left ⟨rfl, hLabel⟩]
    apply Measure.ae_smul_measure
    have hEq : MeasurableSet {τ : Time × Time | p.phase β a τ.1 = p.phase β a τ.2} := by
      have hp : Continuous (p.phase β a) := by cases p <;> unfold phase <;> fun_prop
      exact (isClosed_eq (hp.comp continuous_fst) (hp.comp continuous_snd)).measurableSet
    refine (ae_map_iff (measurable_id.prodMk measurable_id).aemeasurable
      ((p.isClosed_overlap p σ ha hShort i j).measurableSet.inter hEq)).mpr ?_
    exact Eventually.of_forall fun s ↦ ⟨(overlap_same_iff p σ ha hShort i j s s).mpr ⟨rfl, hLabel⟩, rfl⟩
  · rw [phaseLaw, ite_eq_right h]
    simp

/-- Physical canonical comparison times for two enumerated subperiod
pieces, indexed by the actual integer shift in original phase. -/
def comparisonTimes {ι : Type*} (p q : SubperiodFragment) (σ : Equiv.Perm ι)
    {β a : ℝ} (ha : 0 < a) (hShort : 2 * a < β) (i j : ι) : OpenArmComparisonTimes where
  overlap n := {τ | p.overlap q σ β a i j τ.1 τ.2 ∧
    p.phase β a τ.1 - q.phase β a τ.2 = (n : ℝ) * β}
  closed_overlap n := by
    have continuousPhase (f : SubperiodFragment) : Continuous (f.phase β a) := by
      cases f <;> unfold phase <;> fun_prop
    exact (p.isClosed_overlap q σ ha hShort i j).inter
      (isClosed_eq (((continuousPhase p).comp continuous_fst).sub ((continuousPhase q).comp continuous_snd))
        continuous_const)
  phase := p.phaseLaw q β a i j
  sfinite_phase := inferInstance

theorem comparisonTimes_ae_overlap {ι : Type*} (p q : SubperiodFragment) (σ : Equiv.Perm ι)
    {β a : ℝ} (ha : 0 < a) (hShort : 2 * a < β) (i j : ι) :
    ∀ᵐ τ ∂(p.comparisonTimes q σ ha hShort i j).phase, ∃ n, τ ∈ (p.comparisonTimes q σ ha hShort i j).overlap n := by
  filter_upwards [p.phaseLaw_ae_overlap_zero q σ ha hShort i j] with τ hτ
  exact ⟨0, hτ.1, by simp [hτ.2]⟩

theorem exists_mem_comparisonTimes_overlap_iff {ι : Type*} (p q : SubperiodFragment) (σ : Equiv.Perm ι)
    {β a : ℝ} (ha : 0 < a) (hShort : 2 * a < β) (i j : ι) (τ : Time × Time) :
    (∃ n, τ ∈ (p.comparisonTimes q σ ha hShort i j).overlap n) ↔
      p.overlap q σ β a i j τ.1 τ.2 := by
  constructor
  · rintro ⟨_, h⟩
    exact h.1
  · intro h
    obtain ⟨n, hn⟩ := h.1
    exact ⟨n, h, hn⟩

/-- The physical phase measure of each frozen fragment is supported on
the overlap used by the checked Gaussian bath estimate. -/
theorem frozenBath_phase_support {F ι : Type*} (σ : Equiv.Perm ι) (x : ι) (incoming : Bool)
    {β a u : ℝ} (ha : 0 < a) (hShort : 2 * a < β) (hu : 0 ≤ u)
    (hWidth : 2 * u ^ (1 / 4 : ℝ) < a) (fragment : F → SubperiodFragment) (label : F → ι)
    (frozen : F → ℝ → Point) :
    let G := frozenBath σ x incoming β a u ha hu hWidth fragment label frozen
    ∀ i, ∀ᵐ τ ∂(arm incoming).phaseLaw (fragment i) β a (subperiodLeg σ x incoming) (label i),
      G.overlap i τ.1 τ.2 := by
  intro G i
  filter_upwards [(arm incoming).phaseLaw_ae_overlap_zero (fragment i) σ ha hShort
    (subperiodLeg σ x incoming) (label i)] with τ hτ
  exact hτ.1

/-- The separation test on physical torus vertices supplies the lifted
pin gap with the factor used by the coordinate Gaussian estimate. -/
theorem frozenBath_covers_of_torus_separation {F ι : Type*} (L : SideLength)
    (σ : Equiv.Perm ι) (x : ι) (incoming : Bool) {β a u gap : ℝ}
    (ha : 0 < a) (hShort : 2 * a < β) (hu : 0 ≤ u) (hWidth : 2 * u ^ (1 / 4 : ℝ) < a)
    (fragment : F → SubperiodFragment) (label : F → ι) (frozen : F → ℝ → Point) (anchor mark : Point) :
    let G := frozenBath σ x incoming β a u ha hu hWidth fragment label frozen
    let project (p : Point) : Torus L := fun j ↦ (p j : AddCircle L.val)
    (∀ i b c, (arm incoming).cutPhase b = (fragment i).cutPhase c →
      (arm incoming).cutAddress σ (subperiodLeg σ x incoming) b ≠ (fragment i).cutAddress σ (label i) c →
      gap ≤ torusDistance L (project (if b then mark else anchor)) (project (G.lift i (pinTime c)))) →
    G.Covers a u (gap / 2) anchor mark := by
  intro G project hGap
  apply frozenBath_covers σ x incoming ha hShort hu hWidth fragment label frozen anchor mark
  intro i b c hPhase hDistinct
  exact DeletionArmBathGeometry.pinGap_le_dist_of_torus L _ _ (hGap i b c hPhase hDistinct)

end
end BoseEinstein.MarkedSegment.SubperiodFragment
