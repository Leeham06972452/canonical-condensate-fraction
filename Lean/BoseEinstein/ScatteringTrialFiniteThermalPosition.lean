import BoseEinstein.ScatteringTrialFiniteCoherentExpansion
import BoseEinstein.DisplacedThermalTrialWeyl

/-!
# The physical finite-mode thermal position density

The diagonal of the displaced thermal operator in position space equals
the mean density of the coherent Poisson sector, without requiring the
displacement to commute with number.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate BigOperators
open private occupationRepresentative occupationWave_ae_representative
  from BoseEinstein.ScatteringTrialPhysicalForms
open private measurable_coherentSectorAmplitude_joint from BoseEinstein.CoherentPoissonPositionMixture

noncomputable section

private theorem continuous_finiteModeCoherent_shift {A : Finset Mode} (d : A → ℂ) (i : A → ℕ) :
    Continuous (fun z ↦ scatteringFiniteModeCoherent i (d + z)) := by
  unfold scatteringFiniteModeCoherent
  apply continuous_finsetProd
  intro k _
  have hOut : Continuous (fun z ↦ scatteringModeCoherent z (i k)) :=
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 (i k)).continuous.comp continuous_scatteringModeCoherent
  exact hOut.comp (continuous_const.add (continuous_apply k))

private theorem norm_scatteringFiniteModeCoherent_le_one {A : Finset Mode} (z : A → ℂ) (i : A → ℕ) :
    ‖scatteringFiniteModeCoherent i z‖ ≤ 1 := by
  rw [scatteringFiniteModeCoherent, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ ?_)
  exact (lp.norm_apply_le_norm (by norm_num) (scatteringModeCoherent (z k)) (i k)).trans_eq
    (norm_scatteringModeCoherent (z k))

/-- The number-basis matrix entry of the finite product of Weyl-displaced
thermal oscillators. -/
def scatteringFiniteThermalEntry {A : Finset Mode} {q : A → ℝ}
    (hq : ∀ k, 0 < q k) (hq₁ : ∀ k, q k < 1) (d : A → ℂ) (i j : A → ℕ) : ℂ :=
  ∏ k, oneModeWeyl (d k) (scatteringModeThermalOperator (hq k) (hq₁ k)
    ((oneModeWeyl (d k)).symm (lp.single 2 (j k) 1))) (i k)

/-- The diagonal of the finite thermal matrix in physical position
coordinates on the `n`-particle configuration torus. -/
def scatteringFiniteThermalPositionDensity (L : SideLength) {A : Finset Mode} {q : A → ℝ}
    (hq : ∀ k, 0 < q k) (hq₁ : ∀ k, q k < 1) (d : A → ℂ) (n : ℕ)
    (X : Configuration ⟨n, L⟩) : ℂ :=
  ∑ a : ScatteringFiniteModeOccupation A n, ∑ b : ScatteringFiniteModeOccupation A n,
    scatteringFiniteThermalEntry hq hq₁ d (scatteringFiniteModeCount a) (scatteringFiniteModeCount b) *
      (occupationRepresentative ⟨n, L⟩ a.val X * conj (occupationRepresentative ⟨n, L⟩ b.val X))

theorem scatteringFiniteThermalPositionDensity_ae_occupationBasis
    (L : SideLength) {A : Finset Mode} {q : A → ℝ}
    (hq : ∀ k, 0 < q k) (hq₁ : ∀ k, q k < 1) (d : A → ℂ) (n : ℕ) :
    scatteringFiniteThermalPositionDensity L hq hq₁ d n =ᵐ[volume] fun X ↦
      ∑ a : ScatteringFiniteModeOccupation A n, ∑ b : ScatteringFiniteModeOccupation A n,
        scatteringFiniteThermalEntry hq hq₁ d (scatteringFiniteModeCount a) (scatteringFiniteModeCount b) *
          ((occupationBasis ⟨n, L⟩ a.val).val X * conj ((occupationBasis ⟨n, L⟩ b.val).val X)) := by
  have hAE (a : ScatteringFiniteModeOccupation A n) :
      (occupationBasis ⟨n, L⟩ a.val).val =ᵐ[volume] occupationRepresentative ⟨n, L⟩ a.val := by
    rw [occupationBasis_apply]
    exact occupationWave_ae_representative ⟨n, L⟩ a.val
  filter_upwards [ae_all_iff.mpr hAE] with X hX
  simp only [scatteringFiniteThermalPositionDensity, hX]

set_option maxHeartbeats 950000 in
/-- In every particle sector, the physical position density of the
displaced thermal product is exactly the Gaussian average of the
coherent Poisson sector density. -/
theorem integrable_and_integral_scatteringFiniteThermalPositionDensity (L : SideLength)
    {A : Finset Mode} {q : A → ℝ} (hq : ∀ k, 0 < q k) (hq₁ : ∀ k, q k < 1)
    (d : A → ℂ) (n : ℕ) (X : Configuration ⟨n, L⟩) :
    Integrable (fun z : A → ℂ ↦
      ‖coherentSectorAmplitude volume (scatteringFiniteModeAmplitude L A (d + z)) n X‖ ^ 2)
      (scatteringFiniteModeCoherentLaw q) ∧
    (∫ z : A → ℂ, (‖coherentSectorAmplitude volume (scatteringFiniteModeAmplitude L A (d + z)) n X‖ ^ 2 : ℝ)
      ∂scatteringFiniteModeCoherentLaw q) =
      (scatteringFiniteThermalPositionDensity L hq hq₁ d n X).re := by
  let I := ScatteringFiniteModeOccupation A n
  let C (a : I) (z : A → ℂ) := scatteringFiniteModeCoherent (scatteringFiniteModeCount a) (d + z)
  let v (a : I) := occupationRepresentative ⟨n, L⟩ a.val X
  let φ (z : A → ℂ) := coherentSectorAmplitude volume (scatteringFiniteModeAmplitude L A (d + z)) n X
  let K (a b : I) (z : A → ℂ) := C a z * conj (C b z)
  let ρ := scatteringFiniteModeCoherentLaw q
  have hK (a b : I) : Integrable (K a b) ρ := by
    have ha := continuous_finiteModeCoherent_shift d (scatteringFiniteModeCount a)
    have hb := continuous_finiteModeCoherent_shift d (scatteringFiniteModeCount b)
    apply (integrable_const (1 : ℝ)).mono' (ha.mul (Complex.continuous_conj.comp hb)).aestronglyMeasurable
    filter_upwards with z
    change ‖C a z * conj (C b z)‖ ≤ 1
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (norm_scatteringFiniteModeCoherent_le_one _ _)
      (norm_scatteringFiniteModeCoherent_le_one _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hPoint (z : A → ℂ) :
      (‖φ z‖ ^ 2 : ℝ) = (∑ a : I, ∑ b : I, K a b z * (v a * conj (v b)) : ℂ).re := by
    have hφ : φ z = ∑ a : I, C a z * v a :=
      coherentSectorAmplitude_scatteringFiniteMode L A (d + z) n X
    have hφNorm : ‖φ z‖ ^ 2 = (φ z * conj (φ z)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hφNorm, hφ]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    apply congrArg Complex.re
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun b _ ↦ ?_))
    dsimp only [K]
    ring
  have hInt : Integrable (fun z ↦ ∑ a : I, ∑ b : I, K a b z * (v a * conj (v b))) ρ :=
    integrable_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ (hK a b).mul_const _))
  refine ⟨hInt.re.congr (Eventually.of_forall fun z ↦ (hPoint z).symm), ?_⟩
  change (∫ z, ‖φ z‖ ^ 2 ∂ρ) = _
  rw [integral_congr_ae (Eventually.of_forall hPoint)]
  refine (integral_re hInt).trans ?_
  rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ (hK a b).mul_const _))]
  change (∑ a : I, ∫ z, ∑ b : I, K a b z * (v a * conj (v b)) ∂ρ : ℂ).re =
    (scatteringFiniteThermalPositionDensity L hq hq₁ d n X).re
  apply congrArg Complex.re
  simp_rw [integral_finsetSum _ (fun b _ ↦ (hK _ b).mul_const _), integral_mul_const]
  unfold scatteringFiniteThermalPositionDensity
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have h := integral_scatteringFiniteModeCoherent_matrix q hq hq₁ d
    (scatteringFiniteModeCount a) (scatteringFiniteModeCount b)
  change (∫ z, K a b z ∂ρ) = scatteringFiniteThermalEntry hq hq₁ d _ _ at h
  rw [h]

/-- Position measurement of the finite thermal oscillator density after
the Weyl displacements, embedded in physical Fock space. -/
def scatteringFiniteThermalPosition (L : SideLength) {A : Finset Mode} {q : A → ℝ}
    (hq : ∀ k, 0 < q k) (hq₁ : ∀ k, q k < 1) (d : A → ℂ) :
    Measure (CoherentPositionConfiguration (Torus L)) :=
  Measure.sum fun n ↦ Measure.map (Sigma.mk n) ((volume : Measure (Configuration ⟨n, L⟩)).withDensity
    (fun X ↦ ENNReal.ofReal (scatteringFiniteThermalPositionDensity L hq hq₁ d n X).re))

set_option maxHeartbeats 1300000 in
/-- The physical position law of the finite-mode displaced ideal gas
is the Cox process with its finite Fourier Gaussian intensity. -/
theorem scatteringFiniteThermalPosition_eq_cox (L : SideLength)
    {A : Finset Mode} {q : A → ℝ} (hq : ∀ k, 0 < q k) (hq₁ : ∀ k, q k < 1) (d : A → ℂ) :
    scatteringFiniteThermalPosition L hq hq₁ d =
      (scatteringFiniteModeCoherentLaw q).bind (fun z ↦ coherentPoissonPosition
        (coherentIntensity volume (scatteringFiniteModeAmplitude L A (d + z)))) := by
  let ρ := scatteringFiniteModeCoherentLaw q
  let φ (z : A → ℂ) (x : Torus L) := scatteringFiniteModeAmplitude L A (d + z) x
  have hφ : Measurable (fun p : (A → ℂ) × Torus L ↦ φ p.1 p.2) :=
    (continuous_scatteringFiniteModeAmplitude L A).measurable.comp
      ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hInt (z : A → ℂ) : Integrable (fun x ↦ ‖φ z x‖ ^ 2) (volume : Measure (Torus L)) :=
    sq_integrable_scatteringFiniteModeAmplitude L A (d + z)
  rw [← coherentPositionMixture_eq ρ volume hφ hInt]
  ext S hS
  rw [scatteringFiniteThermalPosition, Measure.sum_apply _ hS, coherentPositionMixture, Measure.bind_apply
    hS (measurable_coherentPosition_born volume hφ).aemeasurable]
  simp_rw [Measure.sum_apply _ hS, Measure.map_apply (measurable_coherentPosition_mk _) hS,
    coherentSectorPosition, withDensity_apply _ ((measurable_coherentPosition_mk _) hS)]
  let g (n : ℕ) (z : A → ℂ) (X : Configuration ⟨n, L⟩) :=
    ENNReal.ofReal (‖coherentSectorAmplitude volume (φ z) n X‖ ^ 2)
  have hG (n : ℕ) : Measurable (fun p : (A → ℂ) × Configuration ⟨n, L⟩ ↦ g n p.1 p.2) :=
    ((measurable_coherentSectorAmplitude_joint volume hφ n).norm.pow_const 2).ennreal_ofReal
  rw [lintegral_tsum (fun n ↦ ((hG n).lintegral_prod_right').aemeasurable)]
  refine tsum_congr (fun n ↦ ?_)
  have hVol : (volume : Measure (Configuration ⟨n, L⟩)) = Measure.pi (fun _ : Fin n ↦ volume) :=
    MeasureTheory.volume_pi
  rw [hVol, lintegral_lintegral_swap (f := g n) (hG n).aemeasurable]
  apply lintegral_congr
  intro X
  obtain ⟨h, hEq⟩ := integrable_and_integral_scatteringFiniteThermalPositionDensity L hq hq₁ d n X
  change ENNReal.ofReal (scatteringFiniteThermalPositionDensity L hq hq₁ d n X).re = ∫⁻ z, g n z X ∂ρ
  rw [← hEq, ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ ↦ sq_nonneg _)]

/-- Weyl shift of only the constant mode inside a finite Fourier set. -/
def scatteringFiniteThermalDisplacement (L : SideLength) (A : Finset Mode) (D : ℝ) (k : A) : ℂ :=
  if k.val = 0 then constantOrbitalDisplacement L D else 0

private theorem scatteringFiniteMassiveModeWeight_mem_Ioo (L : SideLength)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (k : Mode) :
    massiveIdealModeWeight L β m k ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold massiveIdealModeWeight
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos ?_)⟩
  exact mul_pos hβ (add_pos_of_nonneg_of_pos
    (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)

/-- The actual massive ideal state with Fourier modes restricted to
`A`, displaced in its constant mode and measured in position space. -/
def scatteringFiniteMassiveThermalPosition (L : SideLength) (A : Finset Mode)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    Measure (CoherentPositionConfiguration (Torus L)) :=
  scatteringFiniteThermalPosition L
    (fun k : A ↦ (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).1)
    (fun k : A ↦ (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).2)
    (scatteringFiniteThermalDisplacement L A D)

/-- When the constant mode is retained, its normalized Fourier
displacement is the spatially constant shift by `√D`. -/
theorem scatteringFiniteModeAmplitude_add_displacement (L : SideLength) (A : Finset Mode)
    (hA : (0 : Mode) ∈ A) {D : ℝ} (hD : 0 ≤ D) (z : A → ℂ) (x : Torus L) :
    scatteringFiniteModeAmplitude L A (scatteringFiniteThermalDisplacement L A D + z) x =
      (Real.sqrt D : ℂ) + scatteringFiniteModeAmplitude L A z x := by
  classical
  let k₀ : A := ⟨0, hA⟩
  simp only [scatteringFiniteModeAmplitude, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single k₀]
  · change (if (0 : Mode) = 0 then constantOrbitalDisplacement L D else 0) * planeWave L 0 x = _
    rw [ite_eq_left rfl, planeWave_zero, constantOrbitalDisplacement, Real.sqrt_mul hD,
      Complex.ofReal_mul, mul_assoc, mul_inv_cancel₀, mul_one]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pow_pos L.property 3)).ne'
  · intro j hj
    have hne : j.val ≠ 0 := fun h ↦ hj (Subtype.ext h)
    simp [scatteringFiniteThermalDisplacement, hne]

/-- The displaced finite massive gas is the Cox process with the same
Bose variances and constant shift as in the scattering trial. -/
theorem scatteringFiniteMassiveThermalPosition_eq_cox (L : SideLength) (A : Finset Mode)
    (hA : (0 : Mode) ∈ A) {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) :
    scatteringFiniteMassiveThermalPosition L A hβ hm D =
      (scatteringFiniteModeCoherentLaw (fun k : A ↦ massiveIdealModeWeight L β m k.val)).bind
        (fun z ↦ coherentPoissonPosition (coherentIntensity volume
          (fun x ↦ (Real.sqrt D : ℂ) + scatteringFiniteModeAmplitude L A z x))) := by
  unfold scatteringFiniteMassiveThermalPosition
  rw [scatteringFiniteThermalPosition_eq_cox]
  have h (z : A → ℂ) :
      scatteringFiniteModeAmplitude L A (scatteringFiniteThermalDisplacement L A D + z) =
        fun x ↦ (Real.sqrt D : ℂ) + scatteringFiniteModeAmplitude L A z x :=
    funext (scatteringFiniteModeAmplitude_add_displacement L A hA hD z)
  simp_rw [h]

end
end BoseEinstein
