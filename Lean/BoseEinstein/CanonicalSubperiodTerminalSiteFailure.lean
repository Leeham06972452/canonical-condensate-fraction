import BoseEinstein.CanonicalSubperiodTerminalPhysicalSiteTests

/-! # The physical site failure event used by terminal intensity -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open scoped ENNReal Classical

noncomputable section

set_option synthInstance.maxSize 512
variable (b : Box) (r radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "Lift" => CanonicalSubperiodArmArray b
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "sample" => canonicalSubperiodFreezeSample b
local notation "visitor" => canonicalSubperiodSiteVisitorFailure b r radius regularity clearance anchorCap visitorCap
local notation "irregular" => canonicalSubperiodSiteIrregularFailure b r radius regularity clearance anchorCap visitorCap
local notation "close" => canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap

set_option synthInstance.maxSize 512
/-- The freezer's site test uses precisely the visitor, regularity and
actual same-phase clearance checks. -/
theorem canonicalSubperiodSitePass_iff_noPhysicalFailures {m : ℕ}
    (site : Child m) (p : Lift) :
    (D).SitePass (sample p) (torusMeshCenter b.side site) ↔
      ¬ visitor site p ∧ ¬ irregular site p ∧ ∀ phase, ¬ close phase site p := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact not_lt_of_ge (le_min h.anchorCap h.visitorCap)
    · rintro ⟨j, hj, hi⟩
      exact h.regular j hj hi
    · rintro phase ⟨i, j, hi, hj, hne, hI, hJ, ha, hb, hclose⟩
      exact (not_le_of_gt (h.separated i j hi hj hne (hI.trans hJ.symm) ha hb)) hclose
  · rintro ⟨hv, hi, hc⟩
    have hcap : ((D).siteVisitors (sample p) (torusMeshCenter b.side site)).card ≤
        min anchorCap visitorCap := le_of_not_gt hv
    refine ⟨hcap.trans (min_le_right _ _), hcap.trans (min_le_left _ _), ?_, ?_⟩
    · intro j hj hbad
      exact hi ⟨j, hj, hbad⟩
    · intro i j hI hJ hne hPhase ha hb
      exact lt_of_not_ge (fun hclose ↦ hc ((D).layout.vertexPhase i)
        ⟨i, j, hI, hJ, hne, rfl, hPhase.symm, ha, hb, hclose⟩)

/-- A singleton failure bound for the local terminal intensity losses.
The mark-shortage test is not needed for the freezing contribution. -/
theorem measure_canonicalSubperiodSitePass_compl_le {m : ℕ}
    (site : Child m) (μ : Measure Lift) (p : ℝ≥0∞)
    (hVisitor : μ {x | visitor site x} ≤ p) (hIrregular : μ {x | irregular site x} ≤ p)
    (hClose : ∀ phase, μ {x | close phase site x} ≤ p) :
    μ {x | ¬ (D).SitePass (sample x) (torusMeshCenter b.side site)} ≤ 5 * p := by
  let A := {x | visitor site x}
  let B := {x | irregular site x}
  let C phase := {x | close phase site x}
  have hEq : {x | ¬ (D).SitePass (sample x) (torusMeshCenter b.side site)} =
      A ∪ (B ∪ ⋃ phase, C phase) := by
    ext x
    simp [canonicalSubperiodSitePass_iff_noPhysicalFailures b r radius regularity clearance anchorCap visitorCap,
      A, B, C]
    tauto
  have hSum : μ (⋃ phase, C phase) ≤ 3 * p := by
    refine (measure_iUnion_le C).trans ?_
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _ : Fin 3, p := Finset.sum_le_sum (fun phase _ ↦ hClose phase)
      _ = _ := by simp [nsmul_eq_mul]
  rw [hEq]
  calc
    _ ≤ μ A + μ (B ∪ ⋃ phase, C phase) := measure_union_le _ _
    _ ≤ p + (p + 3 * p) := add_le_add hVisitor ((measure_union_le _ _).trans (add_le_add hIrregular hSum))
    _ = _ := by ring

theorem measureReal_canonicalSubperiodSitePass_compl_le {m : ℕ}
    (site : Child m) (μ : Measure Lift) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hVisitor : μ {x | visitor site x} ≤ p) (hIrregular : μ {x | irregular site x} ≤ p)
    (hClose : ∀ phase, μ {x | close phase site x} ≤ p) :
    μ.real {x | ¬ (D).SitePass (sample x) (torusMeshCenter b.side site)} ≤ 5 * p.toReal := by
  have h := measure_canonicalSubperiodSitePass_compl_le b r radius regularity clearance anchorCap
    visitorCap site μ p hVisitor hIrregular hClose
  have hLt : (5 : ℝ≥0∞) * p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using ENNReal.toReal_mono hLt h

end
end BoseEinstein


