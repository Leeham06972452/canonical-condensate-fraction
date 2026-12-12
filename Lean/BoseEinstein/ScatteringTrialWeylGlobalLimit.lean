import BoseEinstein.ScatteringTrialWeylPhysicalBounds
import BoseEinstein.ScatteringTrialHardSphereExactForm
import BoseEinstein.ScatteringTrialBoundedSmoothForm
import BoseEinstein.CuttingClosedMeasurement

/-!
# Summed form limit for the cutoff trial

Strong convergence on the occupation columns, together with an
integrable position envelope, gives convergence of the full Weyl energy
trace. The envelope can be chosen from uniform pair and triple bounds.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Topology ENNReal
open private weylScatteringReferenceColumn_eq_zero_or_smul from BoseEinstein.ScatteringTrialProjectedForms

noncomputable section

variable {L : SideLength} {β m D : ℝ}

set_option maxHeartbeats 1000000 in
/-- Fixed-sector occupation form convergence gives the physical form
limit of every one of the Weyl-displaced thermal columns. -/
theorem exists_weylScatteringFilteredForm_limit (v : Interaction) (f : ℕ → ScatteringTrialProfile L)
    (hf : ∀ k, (f k).admissible v)
    {n : ℕ} (i : ℕ × ExcitedOccupation) (G : Configuration ⟨n, L⟩ → ℝ)
    (hOcc : ∀ a : Occupation n, ∃ u : hilbertFormDomain ⟨n, L⟩ v,
      Tendsto (fun k ↦ (f k).occupationForm v (hf k) n a) atTop (𝓝 u) ∧
      ((formEmbedding ⟨n, L⟩ v u).val : Configuration ⟨n, L⟩ → ℂ) =ᵐ[volume]
        fun X ↦ G X • occupationWave ⟨n, L⟩ a X) :
    ∃ u : hilbertFormDomain ⟨n, L⟩ v,
      Tendsto (fun k ↦ weylScatteringFilteredForm (β := β) (m := m) (D := D) (f k) v (hf k) n i) atTop (𝓝 u) ∧
      ((formEmbedding ⟨n, L⟩ v u).val : Configuration ⟨n, L⟩ → ℂ) =ᵐ[volume]
        fun X ↦ G X • (weylScatteringReferenceColumn L β m D n i).val X := by
  let b : Box := ⟨n, L⟩
  let ψ := weylScatteringReferenceColumn L β m D n i
  let W (k : ℕ) := weylScatteringFilteredForm (β := β) (m := m) (D := D) (f k) v (hf k) n i
  have hW (k : ℕ) : formEmbedding b v (W k) = (f k).multiplier n ψ := weylScatteringFilteredForm_embedding (f k) v (hf k) n i
  rcases weylScatteringReferenceColumn_eq_zero_or_smul (L := L) (β := β) (m := m) (D := D) n i with h | ⟨a, z, h⟩
  · change ψ = 0 at h
    have hU (k : ℕ) : W k = 0 := (formEmbedding_injective b v) (by rw [hW, h, map_zero, map_zero])
    refine ⟨0, ?_, ?_⟩
    · change Tendsto W atTop (𝓝 0)
      rw [funext hU]
      exact tendsto_const_nhds
    · change ((formEmbedding b v 0).val : Configuration b → ℂ) =ᵐ[volume] fun X ↦ G X • ψ.val X
      rw [h, map_zero]
      exact Eventually.of_forall (fun X ↦ by simp)
  · change ψ = z • occupationBasis b a at h
    obtain ⟨u, hLim, hWave⟩ := hOcc a
    have hU (k : ℕ) : W k = z • (f k).occupationForm v (hf k) n a := (formEmbedding_injective b v) (by
      rw [hW, h, map_smul, map_smul, (f k).occupationForm_embedding])
    refine ⟨z • u, ?_, ?_⟩
    · change Tendsto W atTop (𝓝 (z • u))
      rw [funext hU]
      exact hLim.const_smul z
    · change ((formEmbedding b v (z • u)).val : Configuration b → ℂ) =ᵐ[volume] fun X ↦ G X • ψ.val X
      rw [h, map_smul]
      filter_upwards [hWave, Lp.coeFn_smul z (formEmbedding b v u).val, Lp.coeFn_smul z (occupationBasis b a).val] with X hX h1 h2
      change (z • (formEmbedding b v u).val) X = G X • (z • (occupationBasis b a).val) X
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, hX, smul_comm]
      rw [occupationBasis_apply]
      rfl

set_option maxHeartbeats 1200000 in
/-- Dominated summation of the strong column-form limits over all
particle numbers and all thermal labels. -/
theorem tendsto_weylScatteringFilteredColumnEnergy_tsum (hβ : 0 < β) (hm : 0 < m)
    (v : Interaction) (f : ℕ → ScatteringTrialProfile L) (hf : ∀ k, (f k).admissible v)
    (u : (p : ℕ × (ℕ × ExcitedOccupation)) → hilbertFormDomain ⟨p.1, L⟩ v)
    (hForm : ∀ p, Tendsto (fun k ↦ weylScatteringFilteredForm (β := β) (m := m) (D := D) (f k) v (hf k) p.1 p.2)
      atTop (𝓝 (u p)))
    {F : CoherentPositionConfiguration (Torus L) → ℝ} (hF : Measurable F) (hF₀ : ∀ x, 0 ≤ F x)
    (hFin : (∫⁻ x, ENNReal.ofReal (F x) ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤)
    (hBound : ∀ᶠ k in atTop, ∀ (x : CoherentPositionConfiguration (Torus L)), (f k).localEnergyCost v 1 x.1 x.2 ≤ F x) :
    Tendsto (fun k ↦ ∑' p, weylScatteringFilteredColumnEnergy (f k) v (hf k) β m D p) atTop
      (𝓝 (∑' p, quadraticEnergy ⟨p.1, L⟩ v (hilbertJetEquiv ⟨p.1, L⟩ (u p).val))) := by
  let K (p : ℕ × (ℕ × ExcitedOccupation)) :=
    excitedOccupationKineticEnergy L p.2.2 * ‖weylScatteringReferenceColumn L β m D p.1 p.2‖ ^ 2
  let B (p : ℕ × (ℕ × ExcitedOccupation)) := ∫ X, F ⟨p.1, X⟩ * ‖(weylScatteringReferenceColumn L β m D p.1 p.2).val X‖ ^ 2
  have hK : Summable K := summable_weylScatteringReferenceColumns_kinetic L hβ hm D
  obtain ⟨hInt, hB⟩ := weylDisplacedThermalPosition_integral_referenceColumns hβ hm hF hF₀ hFin
  apply tendsto_tsum_of_dominated_convergence (hK.add (show Summable B from hB.summable))
  · intro p
    exact (continuous_quadraticEnergy_cut ⟨p.1, L⟩ v).continuousAt.tendsto.comp
      ((hilbertJetEquiv ⟨p.1, L⟩).continuous.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp (hForm p)))
  · filter_upwards [hBound] with k hk p
    let ψ := weylScatteringReferenceColumn L β m D p.1 p.2
    let g (X : Configuration ⟨p.1, L⟩) := (f k).localEnergyCost v 1 p.1 X * ‖ψ.val X‖ ^ 2
    have hg₀ (X : Configuration ⟨p.1, L⟩) : 0 ≤ g X := mul_nonneg ((f k).localEnergyCost_nonneg v zero_le_one p.1 X) (sq_nonneg _)
    have hgL (X : Configuration ⟨p.1, L⟩) : g X ≤ F ⟨p.1, X⟩ * ‖ψ.val X‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hk ⟨p.1, X⟩) (sq_nonneg _)
    have hgM : Measurable g := ((f k).measurable_localEnergyCost v 1 p.1).mul
      ((Lp.stronglyMeasurable ψ.val).measurable.norm.pow_const 2)
    have hg : Integrable g := (hInt p).mono' hgM.aestronglyMeasurable
      (Eventually.of_forall fun X ↦ (Real.norm_of_nonneg (hg₀ X)).symm ▸ hgL X)
    have hMul : ‖(f k).multiplier p.1 ψ‖ ≤ ‖ψ‖ := ((f k).multiplier p.1).le_opNorm ψ |>.trans
      (mul_le_of_le_one_left (norm_nonneg _) ((f k).multiplier_norm_le p.1))
    have h₀ : 0 ≤ weylScatteringFilteredColumnEnergy (f k) v (hf k) β m D p := quadraticEnergy_nonneg _ _ _
    rw [Real.norm_of_nonneg h₀, weylScatteringFilteredColumnEnergy_eq (f k) v (hf k) p hg]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hMul 2)
      (excitedOccupationKineticEnergy_nonneg L p.2.2)) (integral_mono hg (hInt p) hgL)

set_option maxHeartbeats 1000000 in
/-- With an integrable position envelope, the full physical cutoff
occupations identify the limit of the unnormalized global energy trace. -/
theorem exists_weylScatteringFilteredColumnEnergy_limit (hβ : 0 < β) (hm : 0 < m)
    (v : Interaction) (f : ℕ → ScatteringTrialProfile L) (hf : ∀ k, (f k).admissible v)
    (G : (n : ℕ) → Configuration ⟨n, L⟩ → ℝ)
    (hOcc : ∀ n (a : Occupation n), ∃ u : hilbertFormDomain ⟨n, L⟩ v,
      Tendsto (fun k ↦ (f k).occupationForm v (hf k) n a) atTop (𝓝 u) ∧
      ((formEmbedding ⟨n, L⟩ v u).val : Configuration ⟨n, L⟩ → ℂ) =ᵐ[volume]
        fun X ↦ G n X • occupationWave ⟨n, L⟩ a X)
    {F : CoherentPositionConfiguration (Torus L) → ℝ} (hF : Measurable F) (hF₀ : ∀ x, 0 ≤ F x)
    (hFin : (∫⁻ x, ENNReal.ofReal (F x) ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤)
    (hBound : ∀ᶠ k in atTop, ∀ (x : CoherentPositionConfiguration (Torus L)), (f k).localEnergyCost v 1 x.1 x.2 ≤ F x) :
    ∃ u : (p : ℕ × (ℕ × ExcitedOccupation)) → hilbertFormDomain ⟨p.1, L⟩ v,
      (∀ p, ((formEmbedding ⟨p.1, L⟩ v (u p)).val : Configuration ⟨p.1, L⟩ → ℂ) =ᵐ[volume]
        fun X ↦ G p.1 X • (weylScatteringReferenceColumn L β m D p.1 p.2).val X) ∧
      Tendsto (fun k ↦ ∑' p, weylScatteringFilteredColumnEnergy (f k) v (hf k) β m D p) atTop
        (𝓝 (∑' p, quadraticEnergy ⟨p.1, L⟩ v (hilbertJetEquiv ⟨p.1, L⟩ (u p).val))) := by
  have hColumn (p : ℕ × (ℕ × ExcitedOccupation)) :=
    exists_weylScatteringFilteredForm_limit (β := β) (m := m) (D := D) v f hf p.2 (G p.1) (hOcc p.1)
  choose u hForm hWave using hColumn
  exact ⟨u, hWave, tendsto_weylScatteringFilteredColumnEnergy_tsum hβ hm v f hf u hForm hF hF₀ hFin hBound⟩

private theorem sum_fin_le_card_mul {n : ℕ} (S : Finset (Fin n)) {F : Fin n → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i ∈ S, F i ≤ M) : ∑ i ∈ S, F i ≤ (n : ℝ) * M := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (S.card_le_univ.trans_eq (Fintype.card_fin _))) hM

set_option maxHeartbeats 850000 in
/-- Uniform pair gradient and potential bounds give a cubic number
envelope for the local Jastrow energy. -/
theorem ScatteringTrialProfile.localEnergyCost_le_count_cubed (f : ScatteringTrialProfile L) (v : Interaction)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hGradient : ∀ x, f.pairGradient x ≤ A)
    (hPotential : ∀ x, v.scatteringTrialPairPotential L x ≤ B)
    (hFits : ∀ w, v = .bounded w → w.range < L.val / 2)
    (n : ℕ) (X : Configuration ⟨n, L⟩) :
    f.localEnergyCost v 1 n X ≤ (2 * A ^ 2 + B / 2) * (n : ℝ) ^ 3 := by
  have hPair : f.markedPairCost v 1 n X ≤ (n : ℝ) * ((n : ℝ) * (A ^ 2 + B / 2)) := by
    refine sum_fin_le_card_mul _ (by positivity) fun i _ ↦ sum_fin_le_card_mul _ (by positivity) fun j _ ↦ ?_
    let d := X i - X j
    have hd : f.value d ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (f.range d).1 (f.range d).2 2
    have hDel : scatteringTrialDeletedFactor f.value X {i, j} ^ 2 ≤ 1 := by
      have h := scatteringTrialDeletedFactor_mem_Icc f.range X {i, j}
      simpa only [one_pow] using pow_le_pow_left₀ h.1 h.2 2
    have hFirst : f.pairGradient d ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hGradient d) 2
    have hSecond : v.scatteringTrialPairPotential L d / 2 * f.value d ^ 2 ≤ B / 2 :=
      (mul_le_of_le_one_right (div_nonneg (v.scatteringTrialPairPotential_nonneg L d) (by norm_num)) hd).trans
        (div_le_div_of_nonneg_right (hPotential d) (by norm_num))
    rw [one_mul]
    exact (mul_le_of_le_one_right (add_nonneg (sq_nonneg _) (mul_nonneg
      (div_nonneg (v.scatteringTrialPairPotential_nonneg L d) (by norm_num)) (sq_nonneg _))) hDel).trans
      (add_le_add hFirst hSecond)
  have hTriple : f.markedTripleCost n X ≤ (n : ℝ) * ((n : ℝ) * ((n : ℝ) * A ^ 2)) := by
    refine sum_fin_le_card_mul _ (by positivity) fun i _ ↦ sum_fin_le_card_mul _ (by positivity) fun j _ ↦
      sum_fin_le_card_mul _ (sq_nonneg _) fun k _ ↦ ?_
    have hDel : scatteringTrialDeletedFactor f.value X {i, j, k} ^ 2 ≤ 1 := by
      have h := scatteringTrialDeletedFactor_mem_Icc f.range X {i, j, k}
      simpa only [one_pow] using pow_le_pow_left₀ h.1 h.2 2
    calc
      _ ≤ f.pairGradient (X i - X j) * f.pairGradient (X i - X k) :=
        mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hDel
      _ ≤ A * A := mul_le_mul (hGradient _) (hGradient _) (norm_nonneg _) hA
      _ = _ := (pow_two _).symm
  have hCard : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ]
      exact le_mul_of_one_le_right (sq_nonneg _) (Nat.one_le_cast.2 (Nat.succ_pos _))
  calc
    _ ≤ f.markedPairCost v 1 n X + 1 * f.markedTripleCost n X :=
      f.localEnergyCost_le_marked v zero_le_one (v.scatteringTrialPairPotential_even_of_fits L hFits) n X
    _ ≤ (n : ℝ) * ((n : ℝ) * (A ^ 2 + B / 2)) + 1 * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * A ^ 2))) :=
      add_le_add hPair (mul_le_mul_of_nonneg_left hTriple zero_le_one)
    _ = (n : ℝ) ^ 2 * (A ^ 2 + B / 2) + (n : ℝ) ^ 3 * A ^ 2 := by ring
    _ ≤ (n : ℝ) ^ 3 * (A ^ 2 + B / 2) + (n : ℝ) ^ 3 * A ^ 2 := by gcongr
    _ = _ := by ring

end
end BoseEinstein
