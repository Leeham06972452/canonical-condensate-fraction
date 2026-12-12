import BoseEinstein.OpenArmCanonicalPinnedKernel
import BoseEinstein.InteractionEnergy

/-! # Physical pair and bath weights on canonical arm paths -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal BigOperators

noncomputable section

/-- The two physical clocks differ by one specified multiple of the
period on this slice of the pair of normalized times. -/
def openArmEqualPhaseSlice (a₁ t₁ a₂ t₂ period : ℝ) (n : ℤ) : Set (Time × Time) :=
  {p | (a₁ + t₁ * (p.1 : ℝ)) - (a₂ + t₂ * (p.2 : ℝ)) = (n : ℝ) * period}

theorem isClosed_openArmEqualPhaseSlice (a₁ t₁ a₂ t₂ period : ℝ) (n : ℤ) :
    IsClosed (openArmEqualPhaseSlice a₁ t₁ a₂ t₂ period n) :=
  isClosed_eq ((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
    continuous_fst))).sub (continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp continuous_snd)))) continuous_const

/-- The actual torus contact set, tested at all overlapping pairs of
physical clock times. -/
def openArmCanonicalContact (L : SideLength) (overlap : ℤ → Set (Time × Time)) (r : ℝ) :
    Set (ConfigurationPath 1 L × ConfigurationPath 1 L) :=
  {γ | ∃ n τ, τ ∈ overlap n ∧ torusDistance L (γ.1 τ.1 0) (γ.2 τ.2 0) ≤ r}

theorem measurableSet_openArmCanonicalContact (L : SideLength)
    {overlap : ℤ → Set (Time × Time)} (hOverlap : ∀ n, IsClosed (overlap n)) (r : ℝ) :
    MeasurableSet (openArmCanonicalContact L overlap r) := by
  let Y := ConfigurationPath 1 L × ConfigurationPath 1 L
  let C (n : ℤ) : Set (Y × (Time × Time)) :=
    {p | p.2 ∈ overlap n ∧ torusDistance L (p.1.1 p.2.1 0) (p.1.2 p.2.2 0) ≤ r}
  have h₁ : Continuous (fun p : Y × (Time × Time) ↦ p.1.1 p.2.1 0) :=
    (continuous_apply 0).comp (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd.fst))
  have h₂ : Continuous (fun p : Y × (Time × Time) ↦ p.1.2 p.2.2 0) :=
    (continuous_apply 0).comp (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd.snd))
  have hClosed (n : ℤ) : IsClosed (C n) :=
    ((hOverlap n).preimage continuous_snd).inter
      (isClosed_le ((continuous_torusDistance L).comp (h₁.prodMk h₂)) continuous_const)
  have hUnion : openArmCanonicalContact L overlap r = ⋃ n, Prod.fst '' C n := by
    ext γ
    constructor
    · rintro ⟨n, τ, hτ, hd⟩
      exact Set.mem_iUnion.mpr ⟨n, (γ, τ), ⟨hτ, hd⟩, rfl⟩
    · intro h
      obtain ⟨n, ⟨γ', τ⟩, ⟨hτ, hd⟩, rfl⟩ := Set.mem_iUnion.mp h
      exact ⟨n, τ, hτ, hd⟩
  rw [hUnion]
  exact MeasurableSet.iUnion fun n ↦ (isClosedMap_fst_of_compactSpace _ (hClosed n)).measurableSet

/-- The soft periodized action on a pair of arms. The overlap measure
accounts for the physical time spent at equal phases. -/
def openArmCanonicalSoftAction (L : SideLength) (w : BoundedRepulsion) (phase : Measure (Time × Time))
    (γ : ConfigurationPath 1 L × ConfigurationPath 1 L) : ℝ :=
  ∫ τ, w.periodize L (γ.1 τ.1 0 - γ.2 τ.2 0) ∂phase

theorem measurable_openArmCanonicalSoftAction (L : SideLength) (w : BoundedRepulsion)
    (phase : Measure (Time × Time)) [SFinite phase] :
    Measurable (openArmCanonicalSoftAction L w phase) := by
  let Y := ConfigurationPath 1 L × ConfigurationPath 1 L
  have h₁ : Continuous (fun p : Y × (Time × Time) ↦ p.1.1 p.2.1 0) :=
    (continuous_apply 0).comp (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd.fst))
  have h₂ : Continuous (fun p : Y × (Time × Time) ↦ p.1.2 p.2.2 0) :=
    (continuous_apply 0).comp (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd.snd))
  exact ((w.measurable_periodize L).comp (h₁.sub h₂).measurable).stronglyMeasurable
    |>.integral_prod_right' |>.measurable

/-- The physical interaction of two canonical arms, with independent
path coordinates and their own clocks. -/
def openArmCanonicalPairWeight (L : SideLength) (interaction : Interaction)
    (overlap : ℤ → Set (Time × Time)) (phase : Measure (Time × Time)) :
    ConfigurationPath 1 L × ConfigurationPath 1 L → ℝ :=
  match interaction with
  | .bounded w => fun γ ↦ Real.exp (-openArmCanonicalSoftAction L w phase γ)
  | .hardSphere r => (openArmCanonicalContact L overlap r.val)ᶜ.indicator fun _ ↦ 1

theorem measurable_openArmCanonicalPairWeight (L : SideLength) (interaction : Interaction)
    {overlap : ℤ → Set (Time × Time)} (hOverlap : ∀ n, IsClosed (overlap n))
    (phase : Measure (Time × Time)) [SFinite phase] :
    Measurable (openArmCanonicalPairWeight L interaction overlap phase) := by
  cases interaction with
  | bounded w =>
      exact Real.continuous_exp.measurable.comp (measurable_openArmCanonicalSoftAction L w phase).neg
  | hardSphere r =>
      exact measurable_const.indicator (measurableSet_openArmCanonicalContact L hOverlap r.val).compl

theorem openArmCanonicalPairWeight_mem_Icc (L : SideLength) (interaction : Interaction)
    (overlap : ℤ → Set (Time × Time)) (phase : Measure (Time × Time))
    (γ : ConfigurationPath 1 L × ConfigurationPath 1 L) :
    openArmCanonicalPairWeight L interaction overlap phase γ ∈ Set.Icc (0 : ℝ) 1 := by
  cases interaction with
  | bounded w =>
      refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
      exact integral_nonneg (fun _ ↦ w.periodize_nonneg L _)
  | hardSphere r =>
      exact ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) γ,
        Set.indicator_le_self' (fun _ _ ↦ zero_le_one) γ⟩

/-- The pair deficit used by the positive arm expansion. -/
def openArmCanonicalPairDeficit (L : SideLength) (interaction : Interaction)
    (overlap : ℤ → Set (Time × Time)) (phase : Measure (Time × Time))
    (γ : ConfigurationPath 1 L × ConfigurationPath 1 L) : ℝ :=
  1 - openArmCanonicalPairWeight L interaction overlap phase γ

theorem measurable_openArmCanonicalPairDeficit (L : SideLength) (interaction : Interaction)
    {overlap : ℤ → Set (Time × Time)} (hOverlap : ∀ n, IsClosed (overlap n))
    (phase : Measure (Time × Time)) [SFinite phase] :
    Measurable (openArmCanonicalPairDeficit L interaction overlap phase) :=
  measurable_const.sub (measurable_openArmCanonicalPairWeight L interaction hOverlap phase)

theorem openArmCanonicalPairDeficit_mem_Icc (L : SideLength) (interaction : Interaction)
    (overlap : ℤ → Set (Time × Time)) (phase : Measure (Time × Time))
    (γ : ConfigurationPath 1 L × ConfigurationPath 1 L) :
    openArmCanonicalPairDeficit L interaction overlap phase γ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := openArmCanonicalPairWeight_mem_Icc L interaction overlap phase γ
  exact ⟨sub_nonneg.mpr h₁, sub_le_self _ h₀⟩

/-- The one-arm weight includes its individual tests and all physical
interactions with the already frozen paths. -/
def openArmCanonicalBathWeight {F : Type*} [Fintype F] (L : SideLength) (interaction : Interaction)
    (overlap : F → ℤ → Set (Time × Time)) (phase : F → Measure (Time × Time))
    (frozen : F → ConfigurationPath 1 L) (good : Set (LabelledEndpoints ⟨1, L⟩ × ConfigurationPath 1 L)) :
    LabelledEndpoints ⟨1, L⟩ × ConfigurationPath 1 L → ℝ≥0∞ :=
  good.indicator (fun a ↦ ∏ i, ENNReal.ofReal
    (openArmCanonicalPairWeight L interaction (overlap i) (phase i) (a.2, frozen i)))

theorem measurable_openArmCanonicalBathWeight {F : Type*} [Fintype F] (L : SideLength)
    (interaction : Interaction) {overlap : F → ℤ → Set (Time × Time)}
    (hOverlap : ∀ i n, IsClosed (overlap i n)) (phase : F → Measure (Time × Time))
    [∀ i, SFinite (phase i)] (frozen : F → ConfigurationPath 1 L)
    {good : Set (LabelledEndpoints ⟨1, L⟩ × ConfigurationPath 1 L)} (hGood : MeasurableSet good) :
    Measurable (openArmCanonicalBathWeight L interaction overlap phase frozen good) :=
  (Finset.measurable_prod _ (fun i _ ↦
    ((measurable_openArmCanonicalPairWeight L interaction (hOverlap i) (phase i)).comp
      (measurable_snd.prodMk measurable_const)).ennreal_ofReal)).indicator hGood

theorem openArmCanonicalBathWeight_le_one {F : Type*} [Fintype F] (L : SideLength)
    (interaction : Interaction) (overlap : F → ℤ → Set (Time × Time)) (phase : F → Measure (Time × Time))
    (frozen : F → ConfigurationPath 1 L) (good : Set (LabelledEndpoints ⟨1, L⟩ × ConfigurationPath 1 L))
    (a : LabelledEndpoints ⟨1, L⟩ × ConfigurationPath 1 L) :
    openArmCanonicalBathWeight L interaction overlap phase frozen good a ≤ 1 := by
  unfold openArmCanonicalBathWeight
  classical
  refine (Set.indicator_le_self' (fun _ _ ↦ bot_le) a).trans ?_
  exact Finset.prod_le_one (fun i _ ↦ by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (openArmCanonicalPairWeight_mem_Icc L interaction (overlap i) (phase i) (a.2, frozen i)).2)

end
end BoseEinstein
