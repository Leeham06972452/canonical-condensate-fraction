import BoseEinstein.OpenArmWholePeriodOpenRootCutoff
import BoseEinstein.OpenArmWholePeriodCutoffExpansion
import BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm

/-! The positive expansion in an actual reopened whole-period freeze branch. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal BigOperators Classical

open private attachFreezeRecord measurable_attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private openRootFreezeSurvivorKernel_apply openRootSurvivorWeight from BoseEinstein.OpenArmWholePeriodOpenRootCutoff
open private weightedArmMass normalizeWeightedArm normalizeWeightedArm_smul normalizeWeightedArm_isMarkov
  from BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
variable (root : s.Active) (v : Interaction) (x y : Torus b.side)
variable (r reg clearance : ℝ) (cap visitors : ℕ) (F : Finset s.Active) (fill : s.FreezeArm)
variable [Fintype s.Exterior]

local notation "Z" => s.OpenRootFreezeRecord root F
local notation "A" => s.FreezeArm
local notation "U" => RemainingArm F → A
local notation "geom" => s.openRootPhysicalFreezeGeometry root x r reg clearance cap visitors fill
local notation "ends" => s.openRootPhysicalFreezeEnds root x y
local notation "allowed" => OpenArmLocalVertexFreezeGeometry.allowedArms geom Finset.univ F ends fill
local notation "unary" => s.openRootFreezeUnaryDensity root v x F

private def openRootTrialArm (j : RemainingArm F) : Kernel Z A :=
  (s.openRootFreezeArmKernel root x y j.val).comap Prod.fst measurable_fst

private instance (j : RemainingArm F) : IsMarkovKernel (s.openRootTrialArm root x y F j) := by
  unfold openRootTrialArm
  infer_instance

private def openRootTestedArmWeight (j : RemainingArm F) : Z × A → ℝ≥0∞ :=
  {p : Z × A | p.2 ∈ allowed p.1 j}.indicator (unary j)

private theorem measurable_openRootAllowed (j : RemainingArm F) :
    MeasurableSet {p : Z × A | p.2 ∈ allowed p.1 j} :=
  (geom).measurableSet_recordedSectionArmAllowed Finset.univ F ends
    (s.measurable_openRootPhysicalFreezeEnds root x y) fill j

private theorem measurable_openRootTestedArmWeight (j : RemainingArm F) :
    Measurable (s.openRootTestedArmWeight root v x y r reg clearance cap visitors F fill j) :=
  (s.measurable_openRootFreezeUnaryDensity root v x F j).indicator
    (s.measurable_openRootAllowed root x y r reg clearance cap visitors F fill j)

private theorem openRootTestedArmWeight_le_one (j : RemainingArm F) (p : Z × A) :
    s.openRootTestedArmWeight root v x y r reg clearance cap visitors F fill j p ≤ 1 :=
  (indicator_le_self' (fun _ _ ↦ bot_le) p).trans
    (s.physicalFreezeUnaryDensity_le_one F v j (attachFreezeRecord s root x F p.1, p.2))

local notation "ref" => s.openRootTrialArm root x y F
local notation "w" => s.openRootTestedArmWeight root v x y r reg clearance cap visitors F fill
local notation "hW" => s.measurable_openRootTestedArmWeight root v x y r reg clearance cap visitors F fill
local notation "hW₁" => s.openRootTestedArmWeight_le_one root v x y r reg clearance cap visitors F fill

/-- Each reopened arm retains its actual pinned path law with its
individual freeze test and single-arm interaction. -/
def openRootTestedArmKernel (j : RemainingArm F) : Kernel Z A := (ref j).withDensity (Function.curry (w j))

local notation "tested" => s.openRootTestedArmKernel root v x y r reg clearance cap visitors F fill

instance (j : RemainingArm F) : IsFiniteKernel (tested j) :=
  Kernel.isFiniteKernel_withDensity_of_bounded (ref j) ENNReal.one_ne_top (fun z a ↦ hW₁ j (z, a))

theorem openRootTestedArmKernel_apply (z : Z) (j : RemainingArm F) :
    tested j z = ((s.openRootFreezeArmKernel root x y j.val z.1).restrict (allowed z j)).withDensity
      (fun a ↦ unary j (z, a)) := by
  have hw : Measurable (Function.uncurry (Function.curry (w j))) := by simpa only [Function.uncurry_curry] using hW j
  have hA : MeasurableSet (allowed z j) := measurable_prodMk_left (x := z)
    (s.measurable_openRootAllowed root x y r reg clearance cap visitors F fill j)
  rw [openRootTestedArmKernel, Kernel.withDensity_apply _ hw, ← withDensity_indicator hA]
  rfl

/-- Normalize the exact reopened tested arm where its mass is positive. -/
def openRootNormalizedArmKernel (j : RemainingArm F) : Kernel Z A := normalizeWeightedArm (ref j) (hW j)

local notation "normArm" => s.openRootNormalizedArmKernel root v x y r reg clearance cap visitors F fill

instance (j : RemainingArm F) : IsMarkovKernel (normArm j) :=
  normalizeWeightedArm_isMarkov (ref j) (hW j) (hW₁ j)

theorem openRootNormalizedArmKernel_smul (z : Z) (j : RemainingArm F) :
    tested j z univ • normArm j z = tested j z := by
  have hw : Measurable (Function.uncurry (Function.curry (w j))) := by simpa only [Function.uncurry_curry] using hW j
  rw [openRootTestedArmKernel, Kernel.withDensity_apply _ hw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact normalizeWeightedArm_smul (ref j) (hW j) (hW₁ j) z

/-- Conditional independent sampling using the physical tested arms. -/
def openRootNormalizedProductKernel : Kernel Z U := openArmProductKernel normArm

local notation "normalized" => s.openRootNormalizedProductKernel root v x y r reg clearance cap visitors F fill

instance : IsMarkovKernel normalized := by unfold openRootNormalizedProductKernel; infer_instance

variable [DiscreteMeasurableSpace s.Arm]

local notation "survivor" => s.openRootFreezeSurvivorKernel root v x y r reg clearance cap visitors F fill

theorem openRootFreezeSurvivorKernel_eq_pi (z : Z) : survivor z = Measure.pi (fun j ↦ tested j z) := by
  let μ (j : RemainingArm F) := s.openRootFreezeArmKernel root x y j.val z.1
  let h (j : RemainingArm F) (a : A) := unary j (z, a)
  have hAllowed (j : RemainingArm F) : MeasurableSet (allowed z j) := measurable_prodMk_left (x := z)
    (s.measurable_openRootAllowed root x y r reg clearance cap visitors F fill j)
  have hM (j : RemainingArm F) : Measurable (h j) :=
    (s.measurable_openRootFreezeUnaryDensity root v x F j).comp measurable_prodMk_left
  let _ (j : RemainingArm F) : IsProbabilityMeasure (μ j) := inferInstanceAs
    (IsProbabilityMeasure (s.openRootFreezeArmKernel root x y j.val z.1))
  let _ (j : RemainingArm F) : SigmaFinite (μ j) := IsFiniteMeasure.toSigmaFinite _
  let _ (j : RemainingArm F) : IsFiniteMeasure ((μ j).withDensity (h j)) := by
    apply isFiniteMeasure_of_le (μ j)
    calc
      _ ≤ (μ j).withDensity 1 := withDensity_mono (Filter.Eventually.of_forall fun a ↦
        s.physicalFreezeUnaryDensity_le_one F v j (attachFreezeRecord s root x F z, a))
      _ = _ := withDensity_one
  let _ (j : RemainingArm F) : SigmaFinite ((μ j).withDensity (h j)) := IsFiniteMeasure.toSigmaFinite _
  rw [openRootFreezeSurvivorKernel_apply]
  change (Measure.pi μ).withDensity ((univ.pi (allowed z)).indicator (fun a ↦ ∏ j, h j (a j))) = _
  rw [← openArm_restrictProduct_withDensity μ h hM _ (MeasurableSet.univ_pi hAllowed), Measure.restrict_pi_pi]
  apply congrArg Measure.pi
  funext j
  rw [s.openRootTestedArmKernel_apply root v x y r reg clearance cap visitors F fill z j]
  exact restrict_withDensity (hAllowed j) _

theorem openRootFreezeSurvivorKernel_eq_smul_normalized (z : Z) :
    survivor z = (∏ j, tested j z univ) • normalized z := by
  have (j : RemainingArm F) : SigmaFinite (tested j z) := IsFiniteMeasure.toSigmaFinite _
  have (j : RemainingArm F) : SigmaFinite (normArm j z) := IsFiniteMeasure.toSigmaFinite _
  rw [s.openRootFreezeSurvivorKernel_eq_pi root v x y r reg clearance cap visitors F fill z]
  apply Measure.pi_eq
  intro E _
  change ((∏ j, tested j z univ) • Measure.pi (fun j ↦ normArm j z)) (Set.pi univ E) = _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ ↦ congrArg (fun μ : Measure A ↦ μ (E j))
    (s.openRootNormalizedArmKernel_smul root v x y r reg clearance cap visitors F fill z j))

omit [DiscreteMeasurableSpace s.Arm] in
theorem iIndepFun_openRootNormalizedProductKernel (z : Z) :
    iIndepFun (fun (j : RemainingArm F) (a : U) ↦ a j) (normalized z) :=
  iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

omit [Fintype s.Exterior] in
/-- The cutoff edges retain the original anchor indices. -/
def openRootObservedCutoff (z : Z) : Finset (s.MutualEdge F) :=
  s.freezeCutoffEdges F r cap (attachFreezeRecord s root x F z).1.1

local notation "edges" => s.openRootObservedCutoff root x r cap F

omit [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
theorem measurableSet_mem_openRootObservedCutoff (e : s.MutualEdge F) : MeasurableSet {z | e ∈ edges z} :=
  (measurable_attachFreezeRecord s root x F).fst.fst (s.measurableSet_mem_freezeCutoffEdges F r cap e)

/-- The Bernoulli term computed using the actual tested open arm laws. -/
def openRootSelectionWeight (z : Z) (q : ℝ) (sel : RemainingArm F → Bool) : ℝ :=
  cuttingLabelProbability (fun _ ↦ q) sel *
    armInteractionExpansion (edges z) (openArmSupport Sym2.toFinset) q
      (fun H ↦ ∫ u, ∏ e ∈ H, s.freezeMutualDeficit F v e (fun j ↦ u j.val) ∂normalized z) sel

omit [DiscreteMeasurableSpace s.Arm] in
theorem measurable_openRootSelectionWeight (q : ℝ) (sel : RemainingArm F → Bool) :
    Measurable (fun z ↦ s.openRootSelectionWeight root v x y r reg clearance cap visitors F fill z q sel) := by
  let E := s.MutualEdge F
  let g (G : Finset E) (z : Z) := cuttingLabelProbability (fun _ ↦ q) sel *
    armInteractionExpansion G (openArmSupport Sym2.toFinset) q
      (fun H ↦ ∫ u, ∏ e ∈ H, s.freezeMutualDeficit F v e (fun j ↦ u j.val) ∂normalized z) sel
  have hG (G : Finset E) : Measurable (g G) := by
    unfold g armInteractionExpansion
    refine measurable_const.mul (Finset.measurable_sum _ fun H _ ↦ ?_)
    split_ifs
    · apply measurable_const.mul
      have h : Measurable (fun a : U ↦ ∏ e ∈ H, s.freezeMutualDeficit F v e (fun j ↦ a j.val)) :=
        Finset.measurable_prod _ fun e _ ↦ (s.measurable_freezeMutualDeficit F v e).comp
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)
      exact ((h.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := normalized)).measurable
    · exact measurable_const
  have hEdge (e : E) : MeasurableSet {z | e ∈ edges z} := s.measurableSet_mem_openRootObservedCutoff root x r cap F e
  have hFibre (G : Finset E) : MeasurableSet {z | edges z = G} := by
    have hEq : {z | edges z = G} = ⋂ e : E, {z | e ∈ edges z ↔ e ∈ G} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter]
      exact Finset.ext_iff
    rw [hEq]
    apply MeasurableSet.iInter
    intro e
    by_cases he : e ∈ G
    · simpa only [he, iff_true] using hEdge e
    · simp only [he, iff_false]
      exact (hEdge e).compl
  change Measurable (fun z ↦ g (edges z) z)
  have hEq (z : Z) : g (edges z) z = ∑ G : Finset E, {p | edges p = G}.indicator (g G) z := by
    rw [Finset.sum_eq_single (edges z)]
    · exact (indicator_of_mem (show z ∈ {p | edges p = edges z} from rfl) _).symm
    · intro G _ hne
      exact indicator_of_notMem (show z ∉ {p | edges p = G} from Ne.symm hne) _
    · simp
  simp_rw [hEq]
  exact Finset.measurable_sum _ fun G _ ↦ (hG G).indicator (hFibre G)

set_option maxHeartbeats 1500000 in
/-- Integrating the actual reopened survivor branch is exactly the sum
of positive selections, with the joint selection bound. -/
theorem openRootFreezePositiveExpansion (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    (z : Z) {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ e ∈ edges z, (∫ a, s.freezeMutualDeficit F v e (fun j ↦ a j.val) ∂normalized z) ≤ ε) :
    let W := s.openRootSelectionWeight root v x y r reg clearance cap visitors F fill z q
    (∫⁻ a, s.openRootFreezeMutualDensity root v x F (z, a) ∂survivor z) =
      (∏ j, tested j z univ) * ∑ sel : RemainingArm F → Bool, ENNReal.ofReal (W sel) ∧
    (∀ sel, 0 < W sel) ∧
    ∀ R : Finset (RemainingArm F),
      (∑ sel : RemainingArm F → Bool, if ∀ j ∈ R, sel j = true then W sel else 0) /
        (∑ sel, W sel) ≤ (3 * q) ^ R.card := by
  intro W
  let z' := attachFreezeRecord s root x F z
  let d := s.freezeMutualDeficit F v
  let g (a : U) : ℝ := ∏ e ∈ edges z, (1 - d e (fun j ↦ a j.val))
  have hD (e : s.MutualEdge F) (a : U) := s.freezeMutualDeficit_mem_Icc F v e (fun j ↦ a j.val)
  have h := openArmInteractionExpansion_positive_and_joint_inclusion («A» := fun _ : RemainingArm F ↦ A)
    Sym2.toFinset (edges z)
    (s.freezeCutoffEdges_ends_card F r cap z'.1.1) cap (s.freezeCutoffEdges_degree_le F r hr cap z'.1.1)
    d (s.measurable_freezeMutualDeficit F v) (fun (j : RemainingArm F) (a : U) ↦ a j)
    (fun j ↦ measurable_pi_apply j) (s.iIndepFun_openRootNormalizedProductKernel root v x y r reg clearance cap visitors F fill z)
    (fun e a ↦ (hD e a).1) (fun e a ↦ (hD e a).2) hε hq hq₁ hScale hqSmall hMean
  obtain ⟨hSum, hPos, hInclusion⟩ := h
  have hWPos (sel : RemainingArm F → Bool) : 0 < W sel := by
    apply mul_pos _ (hPos sel)
    exact Finset.prod_pos fun j _ ↦ by split <;> linarith
  have hSum' : (∑ sel, W sel) = ∫ a, g a ∂normalized z := hSum
  have hg : Measurable g := Finset.measurable_prod _ fun e _ ↦ measurable_const.sub
    ((s.measurable_freezeMutualDeficit F v e).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val))
  have hg₀ (a : U) : 0 ≤ g a := Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (hD e a).2
  have hg₁ (a : U) : g a ≤ 1 := Finset.prod_le_one₀
    (fun e _ ↦ sub_nonneg.mpr (hD e a).2) (fun e _ ↦ sub_le_self _ (hD e a).1)
  have hgInt : Integrable g (normalized z) := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a ↦ by rw [Real.norm_of_nonneg (hg₀ a)]; exact hg₁ a)
  have hIntegral : (∫⁻ a, ENNReal.ofReal (g a) ∂normalized z) = ∑ sel, ENNReal.ofReal (W sel) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgInt (Filter.Eventually.of_forall hg₀), ← hSum',
      ENNReal.ofReal_sum_of_nonneg (fun sel _ ↦ (hWPos sel).le)]
  refine ⟨?_, hWPos, hInclusion⟩
  calc
    _ = ∫⁻ a, ∏ e ∈ edges z, ENNReal.ofReal (1 - d e (fun j ↦ a j.val)) ∂survivor z := by
      exact lintegral_congr_ae (s.openRootFreezeMutualDensity_eq_cutoff_ae root v x y r reg clearance cap visitors F fill hRange z)
    _ = ∫⁻ a, ENNReal.ofReal (g a) ∂survivor z := by
      apply lintegral_congr
      intro a
      exact (ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ sub_nonneg.mpr (hD e a).2)).symm
    _ = _ := by
      rw [s.openRootFreezeSurvivorKernel_eq_smul_normalized root v x y r reg clearance cap visitors F fill z,
        lintegral_smul_measure, smul_eq_mul, hIntegral]

end
end BoseEinstein.OpenArmWholePeriodStitch
