import BoseEinstein.OpenArmWholePeriodCanonicalGlobalAffinity

/-! The single measured terminal remainder for the warm whole-period comparison. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical BigOperators

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "s" => fun p ↦ WholePeriodCanonicalRawBranch.stitch (b := b) (T := T) (k := k) p
local notation "t" => fun p ↦ WholePeriodCanonicalRawBranch.tag (b := b) (T := T) (k := k) p
local notation "F" => fun p ↦ OpenArmWholePeriodStitch.FreeRootTag.frozen (t p)
local notation "root" => fun p ↦ OpenArmWholePeriodStitch.FreeRootTag.root (t p)
local notation "ν" => fun p ↦ OpenArmWholePeriodStitch.rootRemovedFreezeRecordMeasure (s p) (F p) (root p)
local notation "D" => fun p ↦ WholePeriodCanonicalRawBranch.recorded (b := b) (T := T) (k := k) p
local notation "fill" => fun p ↦ OpenArmWholePeriodStitch.canonicalFreezeFill (s p) (root p)
local notation "hFree" => fun p ↦ OpenArmWholePeriodStitch.active_of_not_mem_recordedNames (s p) (t p)
local notation "hFrozen" => fun p ↦ OpenArmWholePeriodStitch.mem_recordedNames_of_frozen (s p) (t p)
local notation "hSelected" => fun p ↦ OpenArmWholePeriodStitch.mem_recordedNames_of_selected (s p) (t p)

/-- A common root-removed physical record in the representative coordinates
of its realized canonical assignment tag. -/
abbrev WholePeriodCanonicalRemainderFibre (i : Tag) := (s (rep i)).OpenRootFreezeRecord (root (rep i)) (F (rep i))

abbrev WholePeriodCanonicalRemainder := Σ i : Tag, WholePeriodCanonicalRemainderFibre b T k i

local notation "Rem" => WholePeriodCanonicalRemainder b T k

private theorem measurable_wholePeriodRemainder_mk (i : Tag) :
    Measurable (Sigma.mk i : WholePeriodCanonicalRemainderFibre b T k i → Rem) :=
  Measurable.of_le_map (iInf_le _ i)

private theorem measurable_wholePeriodRemainder_of_fibres {Y : Type*} [MeasurableSpace Y] {f : Rem → Y}
    (hf : ∀ i : Tag, Measurable (fun z ↦ f ⟨i, z⟩)) : Measurable f := by
  apply Measurable.of_comap_le
  refine le_iInf fun i ↦ ?_
  rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
  exact (hf i).comap_le

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "norm" => wholePeriodCanonicalNormalization b v T
local notation "markW" => wholePeriodCanonicalMarkWeight b
local notation "affinity" => wholePeriodCanonicalRecordedAffinity b T k v r reg clearance cap visitors
local notation "marginals" => WholePeriodCanonicalPositiveMarginals b v T k r reg clearance cap visitors

/-- The common physical reference incorporates the exact mark weights,
partition function, and two permutation factorials. -/
def wholePeriodCanonicalRemainderReference (α : ℝ) : Measure Rem :=
  norm • ∑ i : Tag, markW α (rep i).2.2.1 • ((ν (rep i)).map (Sigma.mk i))

local notation "μ" => wholePeriodCanonicalRemainderReference b T k v

private theorem lintegral_wholePeriodCanonicalRemainderReference (α : ℝ) {f : Rem → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂μ α) = norm * ∑ i : Tag, markW α (rep i).2.2.1 * ∫⁻ z, f ⟨i, z⟩ ∂ν (rep i) := by
  rw [wholePeriodCanonicalRemainderReference, lintegral_smul_measure, lintegral_finsetSum_measure]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_smul_measure, lintegral_map hf (measurable_wholePeriodRemainder_mk b T k i)]
  rfl

/-- One actual grouped split density on the measured terminal remainder. -/
def wholePeriodCanonicalRemainderDensity (q : ℝ) (x y : Torus b.side) (p : Rem) : ℝ≥0∞ :=
  let j := rep p.1
  (s j).canonicalFibreGroupedPositiveWeight (D j) (t j) (hFree j) (hFrozen j) (hSelected j)
    v r reg clearance cap visitors (fill j) q x y p.2

local notation "g" => wholePeriodCanonicalRemainderDensity b T k v r reg clearance cap visitors

theorem measurable_wholePeriodCanonicalRemainderDensity (q : ℝ) (x y : Torus b.side) : Measurable (g q x y) :=
  measurable_wholePeriodRemainder_of_fibres b T k fun i ↦
    let p := rep i
    (s p).measurable_canonicalFibreGroupedPositiveWeight (D p) (t p) (hFree p) (hFrozen p) (hSelected p)
      v r reg clearance cap visitors (fill p) q x y

theorem lintegral_wholePeriodCanonicalRemainderAffinity_eq (α q : ℝ) (x y : Torus b.side) :
    (∫⁻ p, (g q x x p * g q y y p) ^ (1 / 2 : ℝ) ∂μ α) = norm * affinity α q x y :=
  lintegral_wholePeriodCanonicalRemainderReference b T k v α
    (((measurable_wholePeriodCanonicalRemainderDensity b T k v r reg clearance cap visitors q x x).mul
      (measurable_wholePeriodCanonicalRemainderDensity b T k v r reg clearance cap visitors q y y)).pow_const _)

/-- Terminal restrictions of either diagonal density inherit the exact
global canonical affinity domination. -/
theorem lintegral_wholePeriodCanonicalTerminalAffinity_le_openCycleKernel {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (q : ℝ) (x y : Torus b.side) (hXY : marginals q x y) (hYX : marginals q y x)
    (fₓ fᵧ : Rem → ℝ≥0∞) (hₓ : fₓ ≤ g q x x) (hᵧ : fᵧ ≤ g q y y) :
    (∫⁻ p, (fₓ p * fᵧ p) ^ (1 / 2 : ℝ) ∂μ α) ≤ canonicalOpenCycleKernel b v T x y := by
  calc
    _ ≤ ∫⁻ p, (g q x x p * g q y y p) ^ (1 / 2 : ℝ) ∂μ α := by
      apply lintegral_mono
      intro p
      exact ENNReal.rpow_le_rpow (mul_le_mul' (hₓ p) (hᵧ p)) (by norm_num)
    _ = norm * affinity α q x y := lintegral_wholePeriodCanonicalRemainderAffinity_eq b T k v r reg clearance cap visitors α q x y
    _ ≤ _ := wholePeriodCanonicalRecordedAffinity_mul_le_openCycleKernel b T k v r reg clearance cap visitors hα hα₁ q x y hXY hYX

local notation "S" => wholePeriodCanonicalStitch b T k
local notation "P" => Equiv.Perm (Fin b.particles)

/-- The only branch positivity input is the supported actual normalized
edge mean. This excludes records already carrying zero physical weight. -/
def WholePeriodCanonicalSupportedMean (ε : ℝ) (x y : Torus b.side) : Prop :=
  ∀ (a c : P) (m : Fin b.particles → Bool) (i : (S a c m).Active) (G : Finset (S a c m).Active) (hi : i ∉ G),
    let st := S a c m
    st.OpenRootSupportedMeanBound (st.emptySelectionRootTag i G hi) v x y r reg clearance cap visitors (st.canonicalFreezeFill i) ε

local notation "supported" => WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors

theorem wholePeriodCanonicalPositiveMarginals_of_supportedMean (x y : Torus b.side)
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r) {ε q : ℝ}
    (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : supported ε x y) : marginals q x y := by
  intro a c m i G hi
  let st := S a c m
  exact (st.map_openRootPositiveBranchLaw_snd_and_selection_bound (st.emptySelectionRootTag i G hi)
    v x y r reg clearance cap visitors (st.canonicalFreezeFill i) hRange hr hε hq hq₁ hScale hqSmall
      (hMean a c m i G hi)).1

end
end BoseEinstein
