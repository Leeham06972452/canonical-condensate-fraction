import BoseEinstein.WarmTransportCrossedPhysicalTerminalEvent

/-! The exact positive original-name readout conditional on the deleted
physical label in the warm crossing. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private wholePeriodCanonicalSplitTerminalRecord from BoseEinstein.WarmTransportTaggedDeletion

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "Free" => CanonicalFreeMarks D
local notation "Names" => Free ≃ In
local notation "root" => WholePeriodCanonicalRawBranch.warmTransportOriginalFreeRoot p
local notation "names[" j "]" => {n : Names // n root = j}
local notation "base[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "named[" cross "," n "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitNamed p cross n
local notation "P[" cross "]" => OpenArmWholePeriodStitch.PhysicalFreezeBranchRecord
  (WholePeriodCanonicalRawBranch.crossedStitch p (base[cross]).1 (base[cross]).2) F
local notation "Y" => OpenArmWholePeriodStitch.RootRemovedFreezeRecord s F
  (@OpenArmWholePeriodStitch.FreeRootTag.root b k s t)

private theorem nonempty_warmTransportCrossedRootNames (j : In) : Nonempty names[j] := by
  let a := canonicalRepresentativeFreeAnchors D p.1
  exact ⟨⟨a.trans (Equiv.swap (a root) j), Equiv.swap_apply_left _ _⟩⟩

/-- At a fixed crossing, read the surviving canonical record after
assigning the original names and removing the distinguished one. -/
def warmTransportCrossedEndpointNameRead (cross : In ≃ Out) (n : Names) (z : P[cross]) : Y :=
  (wholePeriodCanonicalSplitTerminalRecord p (named[cross,n]).1 (named[cross,n]).2
    (p.warmTransportCrossedOrbitRead cross n z)).1

theorem measurable_warmTransportCrossedEndpointNameRead (cross : In ≃ Out) (n : Names) :
    Measurable (p.warmTransportCrossedEndpointNameRead cross n) :=
  (wholePeriodCanonicalSplitTerminalRecord p (named[cross,n]).1 (named[cross,n]).2).measurable.fst.comp
    (p.warmTransportCrossedOrbitRead cross n).measurable

/-- The original names are uniform, conditional on the specified
physical seam carrying the distinguished root. -/
def warmTransportCrossedEndpointNameKernel (cross : In ≃ Out) (j : In) : Kernel P[cross] Y where
  toFun z := (Fintype.card names[j] : ℝ≥0∞)⁻¹ •
    ∑ n : names[j], Measure.dirac (p.warmTransportCrossedEndpointNameRead cross n.val z)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    exact measurable_const.mul (Finset.measurable_sum _ fun n _ ↦
      (Measure.measurable_coe hS).comp (Measure.measurable_dirac.comp
        (p.measurable_warmTransportCrossedEndpointNameRead cross n.val)))

instance isMarkovKernel_warmTransportCrossedEndpointNameKernel (cross : In ≃ Out) (j : In) :
    IsMarkovKernel (p.warmTransportCrossedEndpointNameKernel cross j) := by
  let _ := p.nonempty_warmTransportCrossedRootNames j
  have hCard : (Fintype.card names[j] : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun z ↦ ⟨?_⟩⟩
  change ((Fintype.card names[j] : ℝ≥0∞)⁻¹ • ∑ n : names[j],
    Measure.dirac (p.warmTransportCrossedEndpointNameRead cross n.val z)) univ = 1
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Finset.sum_const, Finset.card_univ, nsmul_one]
  exact ENNReal.inv_mul_cancel hCard (ENNReal.natCast_ne_top _)

private theorem warmTransportCrossedEndpointNameKernel_comp (cross : In ≃ Out) (j : In)
    (μ : Measure P[cross]) :
    p.warmTransportCrossedEndpointNameKernel cross j ∘ₘ μ =
      (Fintype.card names[j] : ℝ≥0∞)⁻¹ •
        ∑ n : names[j], μ.map (p.warmTransportCrossedEndpointNameRead cross n.val) := by
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _), Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  change (∫⁻ z, ((Fintype.card names[j] : ℝ≥0∞)⁻¹ • ∑ n : names[j],
      Measure.dirac (p.warmTransportCrossedEndpointNameRead cross n.val z)) S ∂μ) = _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  rw [lintegral_const_mul']
  · congr 1
    erw [lintegral_finsetSum (Finset.univ : Finset names[j])
      (f := fun n (z : P[cross]) ↦ (Measure.dirac (p.warmTransportCrossedEndpointNameRead cross n.val z)) S)
      (fun n _ ↦ (Measure.measurable_coe hS).comp
      (Measure.measurable_dirac.comp (p.measurable_warmTransportCrossedEndpointNameRead cross n.val)))]
    apply Finset.sum_congr rfl
    intro n _
    let f := p.warmTransportCrossedEndpointNameRead cross n.val
    have hf := p.measurable_warmTransportCrossedEndpointNameRead cross n.val
    rw [Measure.map_apply hf hS, ← lintegral_indicator_one (hf hS)]
    exact lintegral_congr fun z ↦ by
      rw [Measure.dirac_apply' _ hS]
      rfl
  · let _ := p.nonempty_warmTransportCrossedRootNames j
    apply ne_of_lt (ENNReal.inv_lt_top.mpr _)
    exact_mod_cast Fintype.card_pos (α := names[j])

set_option maxHeartbeats 2350000 in
/-- The positive canonical endpoint law at one physical crossing is
exactly a sum over retained physical labels, followed by the conditional
uniform original-name kernel at each label. -/
theorem sum_warmTransportCrossedTerminalNames_eq_labelLaw (cross : In ≃ Out)
    (μ : Measure P[cross]) (r : ℝ) (home U : Set X) :
    (∑ n : Names, (μ.restrict (p.warmTransportCrossedPhysicalTerminalEvent
      (base[cross]).1 (base[cross]).2 (n root) r home U)).map (p.warmTransportCrossedEndpointNameRead cross n)) =
      ∑ j : In, (Fintype.card names[j] : ℝ≥0∞) •
        (p.warmTransportCrossedEndpointNameKernel cross j ∘ₘ μ.restrict
          (p.warmTransportCrossedPhysicalTerminalEvent (base[cross]).1 (base[cross]).2 j r home U)) := by
  let event (j : In) := p.warmTransportCrossedPhysicalTerminalEvent (base[cross]).1 (base[cross]).2 j r home U
  let E := Equiv.sigmaFiberEquiv (fun n : Names ↦ n root)
  let G (n : Names) := (μ.restrict (event (n root))).map (p.warmTransportCrossedEndpointNameRead cross n)
  change (∑ n, G n) = _
  rw [← E.sum_comp G, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [p.warmTransportCrossedEndpointNameKernel_comp, smul_smul]
  let _ := p.nonempty_warmTransportCrossedRootNames j
  have hCard : (Fintype.card names[j] : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.mul_inv_cancel hCard (ENNReal.natCast_ne_top _), one_smul]
  apply Finset.sum_congr rfl
  intro n _
  change (μ.restrict (event (n.val root))).map (p.warmTransportCrossedEndpointNameRead cross n.val) = _
  rw [n.property]

end
end BoseEinstein.WholePeriodCanonicalRawBranch
