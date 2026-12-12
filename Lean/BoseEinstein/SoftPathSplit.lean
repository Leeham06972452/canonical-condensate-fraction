import BoseEinstein.SoftPathWeight
import OAI.Analysis.HardSphere.Bridges.NormalizedPrefix

/-!
# Time splitting for the interaction integral

The incoming and outgoing pieces of a path integrate the same potential
over complementary time intervals. Their soft weights therefore multiply
to the weight of the full path.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

private theorem integral_time_eq_intervalIntegral (f : Time → ℝ) :
    (∫ x : Time, f x) = ∫ x in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one x) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc]
  simp only [projIcc_val]

private theorem smul_integral_time_affine (f : Time → ℝ) (g : Time → Time) (c d : ℝ)
    (hg : ∀ x : Time, (g x : ℝ) = d + c * (x : ℝ)) :
    (c * ∫ x : Time, f (g x)) =
      ∫ x in d..d + c, f (projIcc 0 1 zero_le_one x) := by
  let F : ℝ → ℝ := fun x ↦ f (projIcc 0 1 zero_le_one x)
  have heq : (∫ x : Time, f (g x)) = ∫ x in (0 : ℝ)..1, F (d + c * x) := by
    rw [integral_time_eq_intervalIntegral]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hx
    have hxg : (g (projIcc 0 1 zero_le_one x) : ℝ) = d + c * x := by
      rw [hg, projIcc_of_mem _ hx']
    change f (g (projIcc 0 1 zero_le_one x)) = F (d + c * x)
    rw [← hxg]
    simp only [F, projIcc_val]
  rw [heq]
  simpa only [smul_eq_mul, mul_zero, mul_one, add_zero] using
    intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) F c d

/-- The two normalized pieces give the original time integral when weighted
by their respective fractions of elapsed time. -/
theorem integral_time_split (f : Time → ℝ) (hf : Measurable f) {C : ℝ}
    (hbound : ∀ x, ‖f x‖ ≤ C) (u : Time) :
    ((u : ℝ) * ∫ x : Time, f (prefixTime u x)) +
      ((1 - (u : ℝ)) * ∫ x : Time, f (suffixTime u x)) = ∫ x : Time, f x := by
  let F : ℝ → ℝ := fun x ↦ f (projIcc 0 1 zero_le_one x)
  have hmeas : Measurable F := hf.comp continuous_projIcc.measurable
  have hInt {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable F volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    have hconst : IntegrableOn (fun _ : ℝ ↦ C) (Icc a b) :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    exact Integrable.mono' hconst hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x ↦ hbound (projIcc 0 1 zero_le_one x)))
  have hleft := smul_integral_time_affine f (prefixTime u) (u : ℝ) 0
    (fun x ↦ (zero_add ((u : ℝ) * x)).symm)
  have hright := smul_integral_time_affine f (suffixTime u) (1 - (u : ℝ)) (u : ℝ)
    (fun _ ↦ rfl)
  have hlast : (u : ℝ) + (1 - (u : ℝ)) = 1 := by ring
  rw [hleft, hright, zero_add, hlast, integral_time_eq_intervalIntegral]
  exact intervalIntegral.integral_add_adjacent_intervals (hInt u.property.1) (hInt u.property.2)

/-- Multiplicativity of the soft weight across a cut at physical time `s`. -/
theorem softPathWeight_split (b : Box) (v : BoundedRepulsion) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (ω : ConfigurationPath b.particles b.side) :
    softPathWeight b v (s + t) ω =
      softPathWeight b v s (configurationPrefix b.particles b.side (splitTime s t hs ht) ω) *
      softPathWeight b v t (configurationSuffix b.particles b.side (splitTime s t hs ht) ω) := by
  let u := splitTime s t hs ht
  let f : Time → ℝ := fun x ↦ (Interaction.bounded v).pairEnergy b (ω x)
  obtain ⟨C, _, hC⟩ := (Interaction.bounded v).pairEnergy_bounded b
  have hsplit := integral_time_split f
    (((Interaction.bounded v).measurable_pairEnergy b).comp ω.continuous.measurable)
    (C := C) (fun x ↦ by
      simpa only [f, Real.norm_eq_abs, abs_of_nonneg ((Interaction.bounded v).pairEnergy_nonneg b _)]
        using hC (ω x)) u
  have hsu : (s + t) * (u : ℝ) = s := by
    change (s + t) * (s / (s + t)) = s
    field_simp
  have htu : (s + t) * (1 - (u : ℝ)) = t := by
    rw [mul_sub, mul_one, hsu]
    ring
  rw [softPathWeight, softPathWeight, softPathWeight, ← Real.exp_add]
  apply congrArg Real.exp
  change (-(s + t)) * (∫ x : Time, f x) =
    (-s) * (∫ x : Time, f (prefixTime u x)) + (-t) * (∫ x : Time, f (suffixTime u x))
  rw [← hsplit]
  calc
    _ = -((s + t) * (u : ℝ)) * (∫ x : Time, f (prefixTime u x)) +
        -((s + t) * (1 - (u : ℝ))) * (∫ x : Time, f (suffixTime u x)) := by ring
    _ = _ := by rw [hsu, htu]

end
end BoseEinstein
