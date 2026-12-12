import BoseEinstein.CanonicalMarkedColdCoverProfile
import BoseEinstein.CanonicalMarkedColdSingletonHeatAffine

/-! # A canonical weighted visit to a finite cover under strip interpolation -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1400000 in
/-- The first unordered coefficient for a weighted visit to the physical
union of observation balls has the exact normalized Gibbs strip bound.
The bridge domination is supplied by the all-winding estimate. -/
theorem exists_canonicalMarkedColdCoverVisit_le_affineHeatMoment :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧
      ∀ (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
        (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
        {ι : Type} [Fintype ι] [Nonempty ι] (center : ι → Torus b.side) (R : ℝ) (q : ℝ≥0∞),
        0 < partitionFunction (hardSphereEigenenergy (b.withParticles m) a) T →
        0 < partitionFunction (hardSphereEigenenergy (b.withParticles (m + 1)) a) T →
        let B := b.withParticles (m + 1)
        let A := coldCoverRegion b.side R center
        let ψ := fun x ↦ Real.exp (-(2 * c) * coldCoverDistance b.side R center x ^ 2 / s)
        let w := coldArcVisitWeight b.side A q
        ∃ g : Torus b.side → ColdTorusL2 b.side,
          (∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side s ψ x z : ℂ)) ∧
          (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard 1,
              ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)
            ∂canonicalMarkedLoopMeasure B (.hardSphere a) T α) ≤
              (q * C) * ∫⁻ z : Torus b.side, ENNReal.ofReal (coldSingletonAffineMoment b m a T s (g z)) := by
  obtain ⟨c, C, hc, hC, hVisit⟩ := exists_bridgeEndpointKernel_coldArcVisitWeight_le
  refine ⟨c, C, hc, hC, ?_⟩
  intro b m a T α s hs hShort ι _ _ center R q hA hB B A ψ w
  let d := coldCoverDistance b.side R center
  have hOpen : IsOpen A := isOpen_coldCoverRegion b.side R center
  have hw : Measurable w := measurable_coldArcVisitWeight b.side hOpen q
  have hd : Measurable d := (continuous_coldCoverDistance b.side R center).measurable
  have hψ : Measurable ψ := (((hd.pow_const 2).const_mul (-(2 * c))).div_const s).exp
  have hψB (x : Torus b.side) : ψ x ≤ 1 := by
    change Real.exp (-(2 * c) * d x ^ 2 / s) ≤ 1
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)) hs.le
  have hU := hVisit b hs hOpen d (coldCoverDistance_nonneg b.side R center)
    (coldCoverDistance_le_torusDistance b.side R center) q
  exact exists_lintegral_canonicalMarkedColdSingletonWeight_le_affineHeatMoment b m a T α s hs hShort
    hw (q * C) hs hψ hψB hU hA hB

end
end BoseEinstein
