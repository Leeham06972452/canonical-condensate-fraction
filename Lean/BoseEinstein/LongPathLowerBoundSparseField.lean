import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The sparse negative-field estimate

The smoothing estimate of Section 6 is absorbed with the overlap factor
`(r/K)^(1-ν)`. The Gibbs variational bound then controls the envelope
against every trial density, including the density of a state at a cut.
-/

namespace BoseEinstein

/-- From the sparse smoothing inequality and the Gibbs variational bound,
obtain an upper bound on the integral of the envelope against a trial density.
Here `maximumMass` is the maximum of the sector-weighted integrals of the
absolute field and `logPressure` is `log Q(w) / β`. -/
theorem sparseNegativeField_envelopeMass_le
    {count r K ν ε smoothingConstant maximumMass logPressure excessEnergy envelopeMass : ℝ}
    (hr : 0 < r) (hrK : r ≤ K) (hν : ν ≤ 1) (hε : 0 < ε)
    (hconstant : 0 ≤ smoothingConstant) (hcount : 1 ≤ count * r)
    (hmaximum : 0 ≤ maximumMass)
    (hsmall : smoothingConstant * ε * (r / K) ^ (1 - ν) ≤ 1 / 2)
    (hsmooth : maximumMass ≤
      smoothingConstant * ε * (count * r + (r / K) ^ (1 - ν) * (maximumMass + 1)))
    (hpressure : logPressure ≤ maximumMass)
    (hvariational : ε / r ^ 2 * envelopeMass ≤ excessEnergy + logPressure) :
    envelopeMass ≤ r ^ 2 * (excessEnergy / ε + 4 * smoothingConstant * count * r) := by
  have hK : 0 < K := hr.trans_le hrK
  have hquot : r / K ≤ 1 := (div_le_iff₀ hK).mpr (by simpa only [one_mul] using hrK)
  have hratio : (r / K) ^ (1 - ν) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (div_nonneg hr.le hK.le) hquot (sub_nonneg.mpr hν)
  have hbudget : 0 ≤ smoothingConstant * ε := mul_nonneg hconstant hε.le
  have hcost := mul_le_mul_of_nonneg_left hratio hbudget
  have hoverlap := mul_le_mul_of_nonneg_right hsmall hmaximum
  have hsites := mul_le_mul_of_nonneg_left hcount hbudget
  have hmass : maximumMass ≤ 4 * smoothingConstant * ε * (count * r) := by
    linear_combination 2 * hsmooth + 2 * hoverlap + 2 * hcost + 2 * hsites
  have hbound : ε / r ^ 2 * envelopeMass ≤
      excessEnergy + 4 * smoothingConstant * ε * (count * r) := by
    linarith
  have hscaled : envelopeMass * ε ≤
      r ^ 2 * (excessEnergy + 4 * smoothingConstant * ε * (count * r)) := by
    calc
      _ = r ^ 2 * (ε / r ^ 2 * envelopeMass) := by field_simp [hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound (sq_nonneg r)
  calc
    _ ≤ r ^ 2 * (excessEnergy + 4 * smoothingConstant * ε * (count * r)) / ε :=
      (le_div_iff₀ hε).mpr hscaled
    _ = _ := by field_simp [hε.ne']

end BoseEinstein
