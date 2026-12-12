import BoseEinstein.ScatteringTrialProjectedForms

/-!
# The dephased scattering trial as a physical Fock spectral trial

The sector weights are the physical Jastrow traces divided by their
total. Each positive-mass block uses the eigenvectors of the filtered
Weyl operator.
-/

namespace BoseEinstein

noncomputable section

variable {L : SideLength} {β m D Z : ℝ}

/-- The dephased physical scattering trial, with the finite-number and
finite-sector-energy hypotheses supplied by the configuration bounds. -/
def weylScatteringFockSpectralTrial (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (hβ : 0 < β) (hm : 0 < m)
    (hZ : 0 < Z)
    (hTrace : HasSum (weylScatteringSectorTrace (β := β) (m := m) (D := D) f) Z)
    (hNumber : Summable fun n ↦ weylScatteringSectorTrace (β := β) (m := m) (D := D) f n * (n : ℝ))
    (hEnergy : ∀ n, Summable fun i ↦ quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩
      (weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i).val)) :
    FockSpectralTrial L v where
  numberWeight n := weylScatteringSectorTrace (β := β) (m := m) (D := D) f n / Z
  numberWeight_nonneg _ := div_nonneg (tsum_nonneg (fun _ ↦ sq_nonneg _)) hZ.le
  numberWeight_sum := by simpa only [div_self hZ.ne'] using hTrace.div_const Z
  number_summable := by simpa only [div_mul_eq_mul_div] using hNumber.div_const Z
  sector n hn := weylScatteringSectorSpectralTrial f v hf hβ hm n (hEnergy n)
    ((div_pos_iff_of_pos_right hZ).1 hn)

theorem weylScatteringFockSpectralTrial_meanParticles (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (hβ : 0 < β) (hm : 0 < m) (hZ : 0 < Z)
    (hTrace : HasSum (weylScatteringSectorTrace (β := β) (m := m) (D := D) f) Z)
    (hNumber : Summable fun n ↦ weylScatteringSectorTrace (β := β) (m := m) (D := D) f n * (n : ℝ))
    (hEnergy : ∀ n, Summable fun i ↦ quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩
      (weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i).val)) :
    (weylScatteringFockSpectralTrial f v hf hβ hm hZ hTrace hNumber hEnergy).meanParticles =
      (∑' n, weylScatteringSectorTrace (β := β) (m := m) (D := D) f n * (n : ℝ)) / Z := by
  simpa only [FockSpectralTrial.meanParticles, weylScatteringFockSpectralTrial, div_mul_eq_mul_div] using
    (hNumber.hasSum.div_const Z).tsum_eq

private theorem weylScatteringFilteredForm_eq_zero_of_zero_trace
    (f : ScatteringTrialProfile L) (v : Interaction) (hf : f.admissible v) (hβ : 0 < β) (hm : 0 < m)
    (n : ℕ) (i : ℕ × ExcitedOccupation)
    (hTrace : weylScatteringSectorTrace (β := β) (m := m) (D := D) f n = 0) :
    weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i = 0 := by
  let b : Box := ⟨n, L⟩
  let w := weylScatteringReferenceColumn L β m D n
  let G := f.multiplier n
  have hS : Summable (fun j ↦ ‖G (w j)‖ ^ 2) :=
    scatteringTrial_summable_map_normSq w (weylScatteringReferenceColumn_summable L β m D hβ hm n) G
  have hS' : HasSum (fun j ↦ ‖G (w j)‖ ^ 2) 0 := by
    exact (congrArg (fun a : ℝ ↦ HasSum (fun j ↦ ‖G (w j)‖ ^ 2) a) hTrace).mp hS.hasSum
  have hi : ‖G (w i)‖ ^ 2 = 0 := le_antisymm (le_hasSum hS' i (fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)
  have hG : G (w i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  apply formEmbedding_injective b v
  rw [map_zero, weylScatteringFilteredForm_embedding]
  exact hG

set_option maxHeartbeats 800000 in
/-- The energy of each weighted sector is its unnormalized column energy
divided by the total trace, including sectors of zero mass. -/
theorem weylScatteringFockSpectralTrial_weightedSectorEnergy
    (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (hβ : 0 < β) (hm : 0 < m) (hZ : 0 < Z)
    (hTrace : HasSum (weylScatteringSectorTrace (β := β) (m := m) (D := D) f) Z)
    (hNumber : Summable fun n ↦ weylScatteringSectorTrace (β := β) (m := m) (D := D) f n * (n : ℝ))
    (hEnergy : ∀ n, Summable fun i ↦ quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩
      (weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i).val))
    (n : ℕ) :
    (weylScatteringFockSpectralTrial f v hf hβ hm hZ hTrace hNumber hEnergy).weightedSectorEnergy n =
      (∑' i, quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩
        (weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i).val)) / Z := by
  let s := weylScatteringFockSpectralTrial f v hf hβ hm hZ hTrace hNumber hEnergy
  let p := weylScatteringSectorTrace (β := β) (m := m) (D := D) f n
  let u := weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n
  have hWeight : s.numberWeight n = p / Z := rfl
  by_cases hp : 0 < p
  · have hn : 0 < s.numberWeight n := hWeight ▸ div_pos hp hZ
    unfold FockSpectralTrial.weightedSectorEnergy
    rw [dite_eq_left hn]
    change s.numberWeight n * (weylScatteringSectorSpectralTrial f v hf hβ hm n (hEnergy n) hp).energy = _
    rw [hWeight, weylScatteringSectorSpectralTrial, scatteringTrialSectorSpectralTrial_energy,
      weylScatteringFilteredForm_mass]
    change (p / Z) * ((∑' i, quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩ (u i).val)) / p) = _
    field_simp [hp.ne', hZ.ne']
    rfl
  · have hp₀ : p = 0 := le_antisymm (not_lt.mp hp) (tsum_nonneg (fun _ ↦ sq_nonneg _))
    have hn : ¬ 0 < s.numberWeight n := by rw [hWeight, hp₀, zero_div]; exact lt_irrefl _
    unfold FockSpectralTrial.weightedSectorEnergy
    rw [dite_eq_right hn]
    have hZero (i : ℕ × ExcitedOccupation) : u i = 0 :=
      weylScatteringFilteredForm_eq_zero_of_zero_trace f v hf hβ hm n i hp₀
    change 0 = (∑' i, quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩ (u i).val)) / Z
    simp [hZero, quadraticEnergy]

end
end BoseEinstein
