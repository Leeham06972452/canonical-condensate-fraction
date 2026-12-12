import BoseEinstein.ScatteringTrialDisplacedSector
import BoseEinstein.ScatteringTrialPhysicalForms
import BoseEinstein.ScatteringTrialDensityMatrixSector

/-!
# The projected Weyl columns lie in the physical form domain

At fixed particle number, the excited occupations determine the zero
mode. A projected shifted oscillator eigenvector is therefore either
zero or proportional to a single physical occupation wave.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem grandOccupation_particleNumber (x : ℕ × ExcitedOccupation) :
    (grandOccupationZeroModeEquiv.symm x).1 = x.1 + x.2.sum (fun _ n ↦ n) := by
  classical
  change (joinZeroModeCounts x.1 x.2).sum (fun _ n ↦ n) = _
  rw [joinZeroModeCounts, Finsupp.sum_add_index]
  · rw [Finsupp.sum_single_index (by simp), Finsupp.extendDomain_eq_embDomain_subtype,
      Finsupp.sum_embDomain]
  · simp
  · intro _ _ _ _
    rfl

private theorem unique_occupation_of_excited (n : ℕ) :
    Function.Injective (fun a : Occupation n ↦ (grandOccupationZeroModeEquiv ⟨n, a⟩).2) := by
  intro a b h
  let A := grandOccupationZeroModeEquiv ⟨n, a⟩
  let B := grandOccupationZeroModeEquiv ⟨n, b⟩
  have hA := grandOccupation_particleNumber A
  have hB := grandOccupation_particleNumber B
  unfold A at hA
  unfold B at hB
  rw [Equiv.symm_apply_apply] at hA hB
  change n = A.1 + A.2.sum (fun _ m ↦ m) at hA
  change n = B.1 + B.2.sum (fun _ m ↦ m) at hB
  change A.2 = B.2 at h
  have h0 : A.1 = B.1 := by rw [h] at hA; omega
  have he := grandOccupationZeroModeEquiv.injective (Prod.ext h0 h)
  exact eq_of_heq (Sigma.mk.inj he).2

private theorem displacedThermalEigenbasis_apply_eq_zero
    (U : OccupationAmplitudes ℕ ≃ₗᵢ[ℂ] OccupationAmplitudes ℕ)
    (x y : ℕ × ExcitedOccupation) (h : y.2 ≠ x.2) :
    displacedThermalEigenbasis U x y = 0 := by
  classical
  rw [displacedThermalEigenbasis_apply, ← occupationWaveSlice_apply _ y.2 y.1,
    occupationWaveSlice_unitaryLift]
  have hZero : occupationWaveSlice (lp.single 2 x 1 : OccupationAmplitudes (ℕ × ExcitedOccupation))
      y.2 = 0 := by
    apply lp.ext
    funext i
    have hne : (i, y.2) ≠ x := by
      intro hxy
      have hSecond := congrArg (fun a : ℕ × ExcitedOccupation ↦ a.2) hxy
      exact h hSecond
    simp [lp.single_apply, hne]
  rw [hZero, map_zero]
  rfl

/-- The projection of the displaced occupation basis vector is zero or
a scalar multiple of a single physical plane-wave occupation. -/
theorem displacedThermalEigenbasis_sectorWave_eq_zero_or_smul
    (L : SideLength) (U : OccupationAmplitudes ℕ ≃ₗᵢ[ℂ] OccupationAmplitudes ℕ)
    (x : ℕ × ExcitedOccupation) (n : ℕ) :
    displacedOccupationSectorWave L (displacedThermalEigenbasis U x) n = 0 ∨
      ∃ (a : Occupation n) (z : ℂ),
        displacedOccupationSectorWave L (displacedThermalEigenbasis U x) n =
          z • occupationBasis ⟨n, L⟩ a := by
  classical
  let B := occupationBasis ⟨n, L⟩
  let F := displacedThermalEigenbasis U x
  let e (a : Occupation n) := grandOccupationZeroModeEquiv ⟨n, a⟩
  by_cases h : ∃ a : Occupation n, (e a).2 = x.2
  · obtain ⟨a, ha⟩ := h
    refine Or.inr ⟨a, F (e a), B.repr.injective (lp.ext (funext fun j ↦ ?_))⟩
    change B.repr (displacedOccupationSectorWave L F n) j = B.repr (F (e a) • B a) j
    rw [repr_displacedOccupationSectorWave, map_smul, B.repr_self]
    by_cases hj : j = a
    · subst j
      simp [lp.single_apply, e]
    · have hne : (e j).2 ≠ x.2 := fun hj' ↦ hj (unique_occupation_of_excited n (hj'.trans ha.symm))
      have hz := displacedThermalEigenbasis_apply_eq_zero U x (e j) hne
      simpa [F, e, lp.single_apply, hj] using hz
  · refine Or.inl (B.repr.injective (lp.ext (funext fun a ↦ ?_)))
    rw [repr_displacedOccupationSectorWave, map_zero]
    exact displacedThermalEigenbasis_apply_eq_zero U x (e a) (fun ha ↦ h ⟨a, ha⟩)

variable {L : SideLength} {β m D : ℝ}

private theorem weylScatteringReferenceColumn_eq_zero_or_smul (n : ℕ) (i : ℕ × ExcitedOccupation) :
    weylScatteringReferenceColumn L β m D n i = 0 ∨
      ∃ (a : Occupation n) (z : ℂ),
        weylScatteringReferenceColumn L β m D n i = z • occupationBasis ⟨n, L⟩ a := by
  unfold weylScatteringReferenceColumn
  rw [displacedOccupationSectorProjection_apply]
  rcases displacedThermalEigenbasis_sectorWave_eq_zero_or_smul L _ i n with h | ⟨a, z, h⟩
  · exact Or.inl (by rw [h, smul_zero])
  · exact Or.inr ⟨a, _, by rw [h, smul_smul]⟩

/-- The Weyl-displaced Gibbs column, restricted to a particle-number
sector and filtered by the physical Jastrow factor, has a form lift. -/
theorem weylScatteringFilteredColumn_mem_form (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (n : ℕ) (i : ℕ × ExcitedOccupation) :
    f.multiplier n (weylScatteringReferenceColumn L β m D n i) ∈
      Set.range (formEmbedding ⟨n, L⟩ v) := by
  rcases weylScatteringReferenceColumn_eq_zero_or_smul
      (L := L) (β := β) (m := m) (D := D) n i with h | ⟨a, z, h⟩
  · exact ⟨0, by rw [h, map_zero, map_zero]⟩
  · refine ⟨z • f.occupationForm v hf n a, ?_⟩
    rw [map_smul, f.occupationForm_embedding, h, map_smul]

/-- The canonical form lift of the filtered reference column. -/
def weylScatteringFilteredForm (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (n : ℕ) (i : ℕ × ExcitedOccupation) : hilbertFormDomain ⟨n, L⟩ v :=
  (weylScatteringFilteredColumn_mem_form (β := β) (m := m) (D := D) f v hf n i).choose

theorem weylScatteringFilteredForm_embedding (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (n : ℕ) (i : ℕ × ExcitedOccupation) :
    formEmbedding ⟨n, L⟩ v (weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i) =
      f.multiplier n (weylScatteringReferenceColumn L β m D n i) :=
  (weylScatteringFilteredColumn_mem_form (β := β) (m := m) (D := D) f v hf n i).choose_spec

theorem weylScatteringFilteredForm_mass (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (n : ℕ) :
    scatteringTrialSectorMass (weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n) =
      weylScatteringSectorTrace (β := β) (m := m) (D := D) f n := by
  unfold scatteringTrialSectorMass weylScatteringSectorTrace
  simp only [weylScatteringFilteredForm_embedding]

/-- The physical interaction form of a filtered column is the soft pair
energy integrated against its Jastrow-weighted configuration density. -/
theorem weylScatteringFilteredForm_pairEnergy (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (n : ℕ) (i : ℕ × ExcitedOccupation) :
    let u := weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i
    let ψ := displacedOccupationSectorProjection L n
      (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D)) i)
    (∫ X, v.pairEnergy ⟨n, L⟩ X * ‖(hilbertJetEquiv ⟨n, L⟩ u.val).1 X‖ ^ 2) =
      displacedThermalWeight L β m i *
        ∫ X, v.pairEnergy ⟨n, L⟩ X * f.factor n X ^ 2 * ‖ψ.val X‖ ^ 2 := by
  intro u ψ
  rw [← formEmbedding_val, weylScatteringFilteredForm_embedding, weylScatteringReferenceColumn,
    map_smul, ← integral_const_mul]
  let q := displacedThermalWeight L β m i
  let z : ℂ := (Real.sqrt q : ℂ)
  have hz : ‖z‖ ^ 2 = q := by
    dsimp only [z]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (displacedThermalWeight_pos L β m i).le]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul z (f.multiplier n ψ).val, f.multiplier_ae n ψ]
    with X hScale hFilter
  change (z • (f.multiplier n ψ).val) X = z * (f.multiplier n ψ).val X at hScale
  change v.pairEnergy ⟨n, L⟩ X * ‖(z • (f.multiplier n ψ).val) X‖ ^ 2 =
    q * (v.pairEnergy ⟨n, L⟩ X * f.factor n X ^ 2 * ‖ψ.val X‖ ^ 2)
  rw [hScale, hFilter]
  simp only [norm_mul, mul_pow, hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- A finite sector energy and the reference trace bound give the
square-summability needed to transfer the filtered columns to density
eigenvectors. -/
theorem weylScatteringFilteredForm_summable (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (hβ : 0 < β) (hm : 0 < m) (n : ℕ)
    (hEnergy : Summable (fun i ↦ quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩
      (weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i).val))) :
    Summable fun i ↦ ‖weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i‖ ^ 2 := by
  let b : Box := ⟨n, L⟩
  let u := weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n
  let w := weylScatteringReferenceColumn L β m D n
  let E (i : ℕ × ExcitedOccupation) := quadraticEnergy b v (hilbertJetEquiv b (u i).val)
  have hMass : Summable (fun i ↦ ‖formEmbedding b v (u i)‖ ^ 2) := by
    apply (weylScatteringReferenceColumn_summable L β m D hβ hm n).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _)
    intro i
    change ‖formEmbedding b v (u i)‖ ^ 2 ≤ ‖w i‖ ^ 2
    rw [show formEmbedding b v (u i) = f.multiplier n (w i) from
      weylScatteringFilteredForm_embedding f v hf n i]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((f.multiplier n).le_opNorm (w i)).trans
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (f.multiplier_norm_le n) (norm_nonneg (w i)))) 2
  have hBound : Summable (fun i ↦ ‖formEmbedding b v (u i)‖ ^ 2 + E i) := hMass.add hEnergy
  refine hBound.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
  change ‖(u i).val‖ ^ 2 ≤ ‖(formEmbedding b v (u i)).val‖ ^ 2 + E i
  rw [hilbertJet_norm_sq, formEmbedding_val]
  apply add_le_add_right
  unfold E quadraticEnergy
  exact le_add_of_nonneg_right (integral_nonneg (fun X ↦
    mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _)))

/-- The actual filtered Weyl state in a positive-mass sector, normalized by
the configuration integral of its squared Jastrow factor. -/
def weylScatteringSectorSpectralTrial (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (hβ : 0 < β) (hm : 0 < m) (n : ℕ)
    (hEnergy : Summable (fun i ↦ quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩
      (weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i).val)))
    (hMass : 0 < weylScatteringSectorTrace (β := β) (m := m) (D := D) f n) :
    SectorSpectralTrial ⟨n, L⟩ v :=
  scatteringTrialSectorSpectralTrial _ (weylScatteringFilteredForm_summable f v hf hβ hm n hEnergy)
    (by rw [weylScatteringFilteredForm_mass]; exact hMass)

end
end BoseEinstein
