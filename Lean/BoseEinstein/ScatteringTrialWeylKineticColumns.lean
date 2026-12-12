import BoseEinstein.ScatteringTrialOccupationIMS
import BoseEinstein.ScatteringTrialProjectedForms

/-!
# The physical scattering cost of a Weyl column

At fixed number the displaced reference column is a multiple of one
occupation vector. Its reference kinetic eigenvalue is determined by
the excited modes. The excess is a position observable of the original
column.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open private weylScatteringReferenceColumn_eq_zero_or_smul displacedThermalEigenbasis_apply_eq_zero
  from BoseEinstein.ScatteringTrialProjectedForms

noncomputable section

variable {L : SideLength} {β m D : ℝ}

private theorem occupationKineticEnergy_of_nonzero_referenceColumn (n : ℕ) (i : ℕ × ExcitedOccupation)
    (a : Occupation n) {z : ℂ} (hz : z ≠ 0)
    (h : weylScatteringReferenceColumn L β m D n i = z • occupationBasis ⟨n, L⟩ a) :
    occupationKineticEnergy L a = excitedOccupationKineticEnergy L i.2 := by
  classical
  let B := occupationBasis ⟨n, L⟩
  let U := oneModeWeyl (constantOrbitalDisplacement L D)
  let e := grandOccupationZeroModeEquiv ⟨n, a⟩
  have hMatch : e.2 = i.2 := by
    by_contra hn
    have hZero := displacedThermalEigenbasis_apply_eq_zero U i e hn
    let F := displacedThermalEigenbasis U i
    have hProj : B.repr (displacedOccupationSectorProjection L n F) a = F e := by
      rw [displacedOccupationSectorProjection_apply, repr_displacedOccupationSectorWave]
    have hEq : B.repr (weylScatteringReferenceColumn L β m D n i) a = B.repr (z • B a) a :=
      congrArg (fun ψ ↦ B.repr ψ a) h
    change B.repr ((Real.sqrt (displacedThermalWeight L β m i) : ℂ) •
      displacedOccupationSectorProjection L n F) a = B.repr (z • B a) a at hEq
    rw [map_smul, map_smul, B.repr_self] at hEq
    change (Real.sqrt (displacedThermalWeight L β m i) : ℂ) * B.repr (displacedOccupationSectorProjection L n F) a =
      z * (lp.single 2 a (1 : ℂ) : OccupationAmplitudes (Occupation n)) a at hEq
    rw [hProj, show F e = 0 from hZero] at hEq
    exact hz (by simpa [lp.single_apply] using hEq.symm)
  have he : grandOccupationZeroModeEquiv.symm e = ⟨n, a⟩ := Equiv.symm_apply_apply _ _
  have hE := occupationKineticEnergy_zeroModeEquiv L e
  rw [he, hMatch] at hE
  exact hE

/-- The Weyl-column kinetic contribution is the filtered mass times the
excited energy, plus the gradient cost against the original column. -/
theorem weylScatteringFilteredForm_kinetic_eq (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (n : ℕ) (i : ℕ × ExcitedOccupation) :
    let b : Box := ⟨n, L⟩
    let u := weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i
    let ψ := weylScatteringReferenceColumn L β m D n i
    (∑ p : Direction b, ‖(hilbertJetEquiv b u.val).2 p‖ ^ 2) =
      excitedOccupationKineticEnergy L i.2 * ‖formEmbedding b v u‖ ^ 2 +
        ∫ X, f.gradientCost n X * ‖ψ.val X‖ ^ 2 := by
  let b : Box := ⟨n, L⟩
  let u := weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i
  let ψ := weylScatteringReferenceColumn L β m D n i
  have hu : formEmbedding b v u = f.multiplier n ψ := weylScatteringFilteredForm_embedding f v hf n i
  change (∑ p : Direction b, ‖(hilbertJetEquiv b u.val).2 p‖ ^ 2) =
    excitedOccupationKineticEnergy L i.2 * ‖formEmbedding b v u‖ ^ 2 +
      ∫ X, f.gradientCost n X * ‖ψ.val X‖ ^ 2
  by_cases hψ : ψ = 0
  · have hU : u = 0 := (formEmbedding_injective b v) (by rw [hu, hψ, map_zero, map_zero])
    have hInt : (∫ X, f.gradientCost n X * ‖ψ.val X‖ ^ 2) = 0 := by
      rw [hψ]
      calc
        _ = ∫ _ : Configuration b, (0 : ℝ) := by simp
        _ = 0 := integral_zero _ _
    simp [hU, hInt]
  · rcases weylScatteringReferenceColumn_eq_zero_or_smul (L := L) (β := β) (m := m) (D := D) n i with h | ⟨a, z, hz⟩
    · exact (hψ h).elim
    · let U := f.occupationForm v hf n a
      change ψ = z • occupationBasis b a at hz
      have hz₀ : z ≠ 0 := fun h ↦ hψ (hz.trans (by rw [h, zero_smul]))
      have hU : u = z • U := (formEmbedding_injective b v) (by
        rw [hu, hz, map_smul, map_smul, show formEmbedding b v U = _ from f.occupationForm_embedding v hf n a])
      have hRef := occupationKineticEnergy_of_nonzero_referenceColumn n i a hz₀ hz
      have hEnergy := f.occupationForm_kinetic_eq v hf n a
      change (∑ p : Direction b, ‖(hilbertJetEquiv b U.val).2 p‖ ^ 2) =
        occupationKineticEnergy L a * ‖formEmbedding b v U‖ ^ 2 +
          ∫ X, f.gradientCost n X * ‖occupationWave b a X‖ ^ 2 at hEnergy
      have hInt : (∫ X, f.gradientCost n X * ‖ψ.val X‖ ^ 2) =
          ‖z‖ ^ 2 * ∫ X, f.gradientCost n X * ‖occupationWave b a X‖ ^ 2 := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        have hWave : (occupationBasis b a).val = occupationWave b a := by rw [occupationBasis_apply]; rfl
        have hCoe : ψ.val = z • occupationWave b a := by
          have h' := congrArg Subtype.val hz
          change ψ.val = z • (occupationBasis b a).val at h'
          rwa [hWave] at h'
        filter_upwards [Lp.coeFn_smul z (occupationWave b a)] with X hX
        rw [hCoe, hX, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
        ring
      rw [hInt, hU]
      simp only [map_smul, Submodule.coe_smul_of_tower, Prod.smul_snd, Pi.smul_apply, norm_smul, mul_pow,
        ← Finset.mul_sum]
      rw [hEnergy, hRef]
      ring

/-- The local excess energy of the smooth trial, with the chosen kinetic
coefficient, as a nonnegative observable of position alone. -/
def ScatteringTrialProfile.localEnergyCost (f : ScatteringTrialProfile L) (v : Interaction) (c : ℝ)
    (n : ℕ) (X : Configuration ⟨n, L⟩) : ℝ :=
  c * f.gradientCost n X + v.pairEnergy ⟨n, L⟩ X * f.factor n X ^ 2

theorem ScatteringTrialProfile.localEnergyCost_nonneg (f : ScatteringTrialProfile L) (v : Interaction) {c : ℝ}
    (hc : 0 ≤ c) (n : ℕ) (X : Configuration ⟨n, L⟩) : 0 ≤ f.localEnergyCost v c n X :=
  add_nonneg (mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (v.pairEnergy_nonneg ⟨n, L⟩ X) (sq_nonneg _))

theorem ScatteringTrialProfile.measurable_factor (f : ScatteringTrialProfile L) (n : ℕ) :
    Measurable (f.factor n) := by
  have h := (f.factor_contDiff_real n).continuous.measurable.comp (measurable_liftConfiguration ⟨n, L⟩)
  simpa only [Function.comp_def, project_liftConfiguration] using h

theorem ScatteringTrialProfile.measurable_localEnergyCost (f : ScatteringTrialProfile L) (v : Interaction) (c : ℝ)
    (n : ℕ) : Measurable (f.localEnergyCost v c n) :=
  ((f.measurable_gradientCost n).const_mul c).add
    ((v.measurable_pairEnergy ⟨n, L⟩).mul ((f.measurable_factor n).pow_const 2))

/-- The unnormalized reference kinetic term retains the filtered column
mass and the excited occupation label of the original column. -/
def weylScatteringFilteredColumnBaseline (f : ScatteringTrialProfile L) (β m D : ℝ)
    (p : ℕ × (ℕ × ExcitedOccupation)) : ℝ :=
  excitedOccupationKineticEnergy L p.2.2 * ‖f.multiplier p.1 (weylScatteringReferenceColumn L β m D p.1 p.2)‖ ^ 2

/-- The full form energy of the filtered square-root Gibbs-weighted column. -/
def weylScatteringFilteredColumnEnergy (f : ScatteringTrialProfile L) (v : Interaction) (hf : f.admissible v)
    (β m D : ℝ) (p : ℕ × (ℕ × ExcitedOccupation)) : ℝ :=
  quadraticEnergy ⟨p.1, L⟩ v (hilbertJetEquiv ⟨p.1, L⟩
    (weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf p.1 p.2).val)

set_option maxHeartbeats 900000 in
/-- The weighted-column form energy splits into the reference kinetic
term and the actual configuration energy due to the Jastrow factor. -/
theorem weylScatteringFilteredColumnEnergy_eq (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (p : ℕ × (ℕ × ExcitedOccupation))
    (hCost : Integrable fun X ↦ f.localEnergyCost v 1 p.1 X * ‖(weylScatteringReferenceColumn L β m D p.1 p.2).val X‖ ^ 2) :
    weylScatteringFilteredColumnEnergy f v hf β m D p = weylScatteringFilteredColumnBaseline f β m D p +
      ∫ X, f.localEnergyCost v 1 p.1 X * ‖(weylScatteringReferenceColumn L β m D p.1 p.2).val X‖ ^ 2 := by
  let b : Box := ⟨p.1, L⟩
  let u := weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf p.1 p.2
  let ψ := weylScatteringReferenceColumn L β m D p.1 p.2
  let g (X : Configuration b) := f.gradientCost p.1 X * ‖ψ.val X‖ ^ 2
  let h (X : Configuration b) := v.pairEnergy b X * f.factor p.1 X ^ 2 * ‖ψ.val X‖ ^ 2
  have hSplit (X : Configuration b) : f.localEnergyCost v 1 p.1 X * ‖ψ.val X‖ ^ 2 = g X + h X := by
    simp only [ScatteringTrialProfile.localEnergyCost, one_mul, add_mul, g, h, b]
  have hg₀ (X : Configuration b) : 0 ≤ g X := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hh₀ (X : Configuration b) : 0 ≤ h X := mul_nonneg (mul_nonneg (v.pairEnergy_nonneg b X)
    (sq_nonneg _)) (sq_nonneg _)
  have hψ := (Lp.stronglyMeasurable ψ.val).norm.pow 2
  have hgM : AEStronglyMeasurable g volume := (f.measurable_gradientCost p.1).aestronglyMeasurable.mul hψ.aestronglyMeasurable
  have hhM : AEStronglyMeasurable h volume := ((v.measurable_pairEnergy b).mul
    ((f.measurable_factor p.1).pow_const 2)).aestronglyMeasurable.mul hψ.aestronglyMeasurable
  have hCost' : Integrable (fun X ↦ g X + h X) := (funext hSplit) ▸ hCost
  have hg : Integrable g := hCost'.mono' hgM (Eventually.of_forall fun X ↦ by
    rw [Real.norm_of_nonneg (hg₀ X)]
    exact le_add_of_nonneg_right (hh₀ X))
  have hh : Integrable h := hCost'.mono' hhM (Eventually.of_forall fun X ↦ by
    rw [Real.norm_of_nonneg (hh₀ X)]
    exact le_add_of_nonneg_left (hg₀ X))
  have hPotential : (∫ X, v.pairEnergy b X * ‖(hilbertJetEquiv b u.val).1 X‖ ^ 2) = ∫ X, h X := by
    have hWave : (hilbertJetEquiv b u.val).1 = (f.multiplier p.1 ψ).val := by
      rw [← formEmbedding_val, show formEmbedding b v u = f.multiplier p.1 ψ from
        weylScatteringFilteredForm_embedding f v hf p.1 p.2]
    rw [hWave]
    apply integral_congr_ae
    filter_upwards [f.multiplier_ae p.1 ψ] with X hX
    rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (f.factor_mem_Icc p.1 X).1]
    exact (mul_assoc _ _ _).symm
  change (∑ q : Direction b, ‖(hilbertJetEquiv b u.val).2 q‖ ^ 2) +
    (∫ X, v.pairEnergy b X * ‖(hilbertJetEquiv b u.val).1 X‖ ^ 2) = _
  rw [hPotential, weylScatteringFilteredForm_kinetic_eq (β := β) (m := m) (D := D) f v hf p.1 p.2]
  change excitedOccupationKineticEnergy L p.2.2 * ‖formEmbedding b v u‖ ^ 2 + (∫ X, g X) + (∫ X, h X) = _
  rw [show formEmbedding b v u = f.multiplier p.1 ψ from weylScatteringFilteredForm_embedding f v hf p.1 p.2,
    show _ = (fun X ↦ g X + h X) from funext hSplit, integral_add hg hh, ← add_assoc]
  rfl

end
end BoseEinstein
