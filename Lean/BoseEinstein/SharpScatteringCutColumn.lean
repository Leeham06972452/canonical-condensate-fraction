import BoseEinstein.SharpScatteringCutBathMeasure
import BoseEinstein.SharpScatteringCutBasis
import BoseEinstein.SharpScatteringLabelReindex

/-! # The cut spectator columns in the standard local sectors -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Classical ENNReal NNReal
open private cutInsideMeasure_eq_pi cutInsideReindex cutBranchColumn
  from BoseEinstein.CanonicalTerminalOccupationProjection

noncomputable section

variable {b : Box} {S : Finset (Fin b.particles)} {l : ℝ}

/-- The ordering of the labels used by the canonical Cartesian cut. -/
def annularCutFiniteLabelEquiv (S : Finset (Fin b.particles)) : S ≃ Fin S.card :=
  (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))

local notation "R" => annularScatteringCutCube l
local notation "μ₀" => annularCutRootMeasure l

private theorem measurePreserving_annularCutInsideId :
    MeasurePreserving id (shellConfigurationMeasure μ₀ S) (cutInsideMeasure b S R) := by
  rw [cutInsideMeasure_eq_pi]
  exact MeasurePreserving.id _

theorem annularCutInside_reindex_cancel (f : Lp ℂ 2 (cutInsideMeasure b S R)) :
    shellConfigurationReindex μ₀ (annularCutFiniteLabelEquiv S) (cutInsideReindex b S R f) =
      Lp.compMeasurePreservingₗᵢ ℂ id (measurePreserving_annularCutInsideId (l := l)) f := by
  let e := annularCutFiniteLabelEquiv S
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin S.card ↦ Fin 3 → ℝ) e
  let E' := MeasurableEquiv.piCongrLeft (fun _ : S ↦ Fin 3 → ℝ) e.symm
  let hE : MeasurePreserving E (shellConfigurationMeasure μ₀ S)
      (shellConfigurationMeasure μ₀ (Fin S.card)) :=
    measurePreserving_piCongrLeft (fun _ : Fin S.card ↦ μ₀) e
  let hE' : MeasurePreserving E' (shellConfigurationMeasure μ₀ (Fin S.card)) (cutInsideMeasure b S R) :=
    (cutInsideMeasure_eq_pi b S R).symm ▸ measurePreserving_piCongrLeft (fun _ : S ↦ μ₀) e.symm
  change Lp.compMeasurePreserving E hE (Lp.compMeasurePreserving E' hE' f) =
    Lp.compMeasurePreserving id (measurePreserving_annularCutInsideId (l := l)) f
  rw [← Lp.compMeasurePreserving_comp_apply f hE' hE]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f (hE'.comp hE),
    Lp.coeFn_compMeasurePreserving f (measurePreserving_annularCutInsideId (l := l))] with x hx hx'
  have hInverse : E' (E x) = x := by
    funext k
    calc
      E' (E x) k = E' (E x) (e.symm (e k)) :=
        congrArg (E' (E x)) (e.symm_apply_apply k).symm
      _ = E x (e k) := Equiv.piCongrLeft_apply_apply _ _ _ _
      _ = x k := Equiv.piCongrLeft_apply_apply _ _ _ _
  exact hx.trans ((congrArg f hInverse).trans hx'.symm)

theorem annularCutInside_rootSplit_reindex (i : S) (f : Lp ℂ 2 (cutInsideMeasure b S R)) :
    Lp.compMeasurePreservingₗᵢ ℂ (splitShellConfiguration i).symm
        (measurePreserving_split_annularCutInside (l := l) i) f =
      Lp.compMeasurePreservingₗᵢ ℂ (splitShellConfiguration i).symm
        ((measurePreserving_splitShellConfiguration μ₀ i).symm (splitShellConfiguration i))
        (shellConfigurationReindex μ₀ (annularCutFiniteLabelEquiv S) (cutInsideReindex b S R f)) := by
  rw [annularCutInside_reindex_cancel]
  exact Lp.compMeasurePreserving_comp_apply f (measurePreserving_annularCutInsideId (l := l))
    ((measurePreserving_splitShellConfiguration μ₀ i).symm (splitShellConfiguration i))

/-- The spectator column in split Cartesian coordinates is obtained from the
standard sector column by reversing the label reindex, then splitting the root. -/
theorem localExchangeOutputColumn_annularCutCartesianJointWave_eq_cutBranchColumn
    {J : Finset (Fin b.particles) → Type*}
    (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S R)))
    (i : S) (hL : 1 + 6 * l ≤ b.side.val) (g : ConfigurationL2 b) (a : J S) :
    localExchangeOutputColumn (annularCutCartesianJointWave i hL g) (B S a) =
      Lp.compMeasurePreservingₗᵢ ℂ (splitShellConfiguration i).symm
        ((measurePreserving_splitShellConfiguration μ₀ i).symm (splitShellConfiguration i))
        (shellConfigurationReindex μ₀ (annularCutFiniteLabelEquiv S)
          (cutBranchColumn b (Q := R) (measurableSet_localHalfOpenCube _ _)
            (annularScatteringCutCube_subset_fundamental b.side hL) B g S a)) := by
  have h := localExchangeOutputColumn_annularCutCartesianJointWave i hL g (B S a)
  exact h.trans (annularCutInside_rootSplit_reindex i _)

section PairNorm

variable (hl : 0 < l)

local notation "P" => annularScatteringPartnerCube l
local notation "K" => annularScatteringCartesianKernel l
local notation "D" => annularScatteringCartesianExclusion l
set_option quotPrecheck false in
local notation "C" => (sharpScatteringAnnulus_data hl).2.2.2.choose
local notation "hP" => measurableSet_localHalfOpenCube (fun _ ↦ 3 * l) 1
local notation "hK" => measurable_annularScatteringCartesianKernel l
local notation "hD" => measurableSet_annularScatteringCartesianExclusion l
local notation "hC" => annularScatteringCartesianKernel_rowBound hl

/-- Parseval identifies a Cartesian joint shell pair norm with the convergent
sum of its shell pair norms on the canonical cut columns. -/
theorem hasSum_annularCutCartesianJointPairOperator_cutBranchColumn
    {J : Finset (Fin b.particles) → Type*}
    (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S R)))
    (i : S) (j : {k : S // k ≠ i}) (hL : 1 + 6 * l ≤ b.side.val) (g : ConfigurationL2 b) :
    HasSum (fun a ↦ ‖isolatedShellPairOperator μ₀ K P D hK hP hD C hC i j
        (shellConfigurationReindex μ₀ (annularCutFiniteLabelEquiv S)
          (cutBranchColumn b (Q := R) (measurableSet_localHalfOpenCube _ _)
            (annularScatteringCutCube_subset_fundamental b.side hL)
            B g S a))‖ ^ 2)
      (‖annularCutCartesianJointPairOperator i hl j (annularCutCartesianJointWave i hL g)‖ ^ 2) := by
  let ν := annularCutCoordinateBathMeasure μ₀ i
  let τ := cutOutsideMeasure b S R
  let E := finiteMeasureL2HilbertBasis (Measure.prod μ₀ ν)
  let F := annularCutCartesianBathHilbertBasis l i
  let Row := isolatedShellRow K P D j
  have hRow : Measurable Row := measurable_isolatedShellRow hK hP hD j
  let G := annularCutCartesianJointWave i hL g
  let T := annularCutCartesianJointPairOperator i hl j
  have hSum := hasSum_localExchangeOutputColumn_norm_sq (μ := ν) (ν := τ) F (B S) (T G)
  refine hSum.congr_fun (fun a ↦ ?_)
  have hCol := shellSpectatorOperator_outputColumn Row hRow C (isolatedShellRow_bound hC P D j)
    E (B S) G (B S a)
  change localExchangeOutputColumn (T G) (B S a) =
    shellFibreOperator Row hRow C (isolatedShellRow_bound hC P D j)
      (localExchangeOutputColumn G (B S a)) at hCol
  have hR := localExchangeOutputColumn_annularCutCartesianJointWave_eq_cutBranchColumn B i hL g a
  change localExchangeOutputColumn G (B S a) = _ at hR
  exact (congrArg (fun u : Lp ℂ 2 ν ↦ ‖u‖ ^ (2 : ℕ))
    (hCol.trans (congrArg (shellFibreOperator Row hRow C (isolatedShellRow_bound hC P D j)) hR))).symm

theorem annularCutCartesianJointPairOperator_norm_sq_eq_tsum_cutBranchColumn
    {J : Finset (Fin b.particles) → Type*}
    (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S R)))
    (i : S) (j : {k : S // k ≠ i}) (hL : 1 + 6 * l ≤ b.side.val) (g : ConfigurationL2 b) :
    ‖annularCutCartesianJointPairOperator i hl j (annularCutCartesianJointWave i hL g)‖ ^ 2 =
      ∑' a, ‖isolatedShellPairOperator μ₀ K P D hK hP hD C hC i j
        (shellConfigurationReindex μ₀ (annularCutFiniteLabelEquiv S)
          (cutBranchColumn b (Q := R) (measurableSet_localHalfOpenCube _ _)
            (annularScatteringCutCube_subset_fundamental b.side hL)
            B g S a))‖ ^ 2 :=
  (hasSum_annularCutCartesianJointPairOperator_cutBranchColumn hl B i j hL g).tsum_eq.symm

end PairNorm

end
end BoseEinstein
