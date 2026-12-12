import BoseEinstein.CanonicalSubperiodTerminalCellIntensity

/-! # Recombining the terminal conditional kernels on the canonical exterior -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "E[" k "]" => CanonicalSubperiodPairCellFibre b (Sigma.fst k) (Sigma.snd k)
local notation "ν[" q "," hm "]" => canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance
  anchorCap visitorCap baseline fill q hm
local notation "intensity" => canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The conditional kernel on each physical cell has the correct weighted deletion law. -/
def CanonicalSubperiodTerminalCellKernelMatches {m : ℕ} (hm : 0 < m) (q : ℝ)
    (site : Child m) (denom : ℝ) (Q : Set Pos)
    (K : ∀ k : CanonicalSubperiodTerminalCellIndex b m, Kernel E[k] Ω) : Prop :=
  ∀ k, K k ∘ₘ (ν[q,hm] k).withDensity (fun e ↦ ENNReal.ofReal (intensity hm k site denom Q e)) =
    canonicalSubperiodPairTerminalCellOrbitMeasure b k.1 v l hr radius regularity clearance anchorCap
      visitorCap baseline fill q hm k.2 site denom Q

/-- The intensity-weighted kernel on the canonical exterior gives the
original unary remainder measure, using the same cell masses on both sides. -/
theorem canonicalSubperiodTerminalUnaryRemainderMeasure_eq_cellKernel
    (hl : 0 < l) (T : Temperature) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {m : ℕ} (hm : 0 < m) (site : Child m) {α : ℝ} (hα : 0 < α)
    (Q : Set Pos) (hQ : 0 < (volume : Measure Pos).real Q)
    (K : ∀ k : CanonicalSubperiodTerminalCellIndex b m, Kernel E[k] Ω)
    (hK : CanonicalSubperiodTerminalCellKernelMatches b v l hr radius regularity clearance anchorCap visitorCap
      baseline fill hm q site (α * (volume : Measure Pos).real Q) Q K) :
    canonicalSubperiodTerminalUnaryRemainderMeasure v l hr radius regularity clearance anchorCap
      visitorCap baseline fill T (subperiodTerminalSiteRetention site) q (torusMeshWidth b.side m) α Q =
    deletionSigmaKernel K ∘ₘ (canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill T q hm).withDensity (fun e ↦ ENNReal.ofReal
        (canonicalSubperiodTerminalIntensity v hr radius regularity clearance anchorCap visitorCap
          baseline fill hm site (α * (volume : Measure Pos).real Q) Q e)) := by
  let denom := α * (volume : Measure Pos).real Q
  rw [canonicalSubperiodTerminalUnaryRemainderMeasure_eq_cellOrbitSum b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl T hq hq₁ hm site hα Q hQ,
    canonicalSubperiodTerminalCellEnvironment_eq_sigma]
  change _ = deletionSigmaKernel K ∘ₘ (deletionSigmaEnvironment _ (ν[q,hm])).withDensity
    (fun e ↦ ENNReal.ofReal (intensity hm e.1 site denom Q e.2))
  rw [deletionSigmaKernel_comp_withDensity (fun k ↦ canonicalSubperiodPairFibreWeight b v T k.1)
    (ν[q,hm]) K (fun k e ↦ ENNReal.ofReal (intensity hm k site denom Q e))
    (fun k ↦ (measurable_canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
      anchorCap visitorCap baseline fill hm k site denom Q).ennreal_ofReal)]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (canonicalSubperiodPairFibreWeight b v T k.1 • ·) (hK k).symm

end
end BoseEinstein
