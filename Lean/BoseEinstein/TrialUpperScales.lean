import BoseEinstein.RescaledIdealHealingLength
import BoseEinstein.CoherentLocalQuartic
import BoseEinstein.SharpFreeEnergyDensityInterpolationPrefactor
import BoseEinstein.SharpScatteringErrorAbsorptionFreeEnergy

/-! # Scales and uniform errors in the scattering upper trial -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private theorem trial_rpow_split {u a b : ℝ} (hu : 0 < u) (h : a = 1 + b) :
    u ^ a = u * u ^ b := by rw [h, Real.rpow_add hu, Real.rpow_one]

/-- The entropy parameter balances the cubic normalization cost and the
quadratic cumulant cost at the same order and satisfies the required smallness
relative to the mass. -/
theorem trialUpper_entropyParameter {u : ℝ} (hu : 0 < u) :
    let m := u ^ (5 / 4 : ℝ)
    let t := Real.sqrt (m * u ^ 3)
    0 < t ∧ t = u ^ (17 / 8 : ℝ) ∧ t / m = u ^ (7 / 8 : ℝ) ∧
      u ^ 3 / t = u ^ (7 / 8 : ℝ) ∧ (t ^ 2 / m) / t = u ^ (7 / 8 : ℝ) := by
  let m := u ^ (5 / 4 : ℝ)
  let t := Real.sqrt (m * u ^ 3)
  have hm : 0 < m := Real.rpow_pos_of_pos hu _
  have ht : 0 < t := Real.sqrt_pos.2 (mul_pos hm (pow_pos hu _))
  have hPow : t = u ^ (17 / 8 : ℝ) := by
    dsimp only [t, m]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hu, ← Real.rpow_mul hu.le]
    norm_num
  have htm : t / m = u ^ (7 / 8 : ℝ) := by
    rw [hPow, show m = u ^ (5 / 4 : ℝ) from rfl, div_eq_mul_inv, ← Real.rpow_neg hu.le,
      ← Real.rpow_add hu]
    norm_num
  have hEq : t ^ 2 = m * u ^ 3 := Real.sq_sqrt (mul_nonneg hm.le (pow_nonneg hu.le _))
  have hQuad : t ^ 2 / m / t = t / m := by field_simp [hm.ne', ht.ne']
  have hNorm : u ^ 3 / t = t ^ 2 / m / t := by rw [hEq, mul_div_cancel_left₀ _ hm.ne']
  exact ⟨ht, hPow, htm, hNorm.trans (hQuad.trans htm), hQuad.trans htm⟩

/-- The two-sided entropy or cumulant inequality at the balanced parameter
gives the manuscript's explicit rate for the specific means. -/
theorem trialUpper_meanShift_of_entropy {u V Y Y₀ Cnorm Cmoment c : ℝ} (hu : 0 < u) (hV : 0 < V)
    (hc : u ^ (7 / 8 : ℝ) ≤ c)
    (hEnt : ∀ t, 0 < t → t ≤ c * u ^ (5 / 4 : ℝ) →
      |Y - Y₀| ≤ (Cnorm * V * u ^ 3 + Cmoment * V * t ^ 2 / u ^ (5 / 4 : ℝ)) / t) :
    |Y / V - Y₀ / V| ≤ (Cnorm + Cmoment) * u ^ (7 / 8 : ℝ) := by
  let m := u ^ (5 / 4 : ℝ)
  let t := Real.sqrt (m * u ^ 3)
  obtain ⟨ht, _, htDiv, hNorm, hQuad⟩ := trialUpper_entropyParameter hu
  have hm : 0 < m := Real.rpow_pos_of_pos hu _
  have htm : t ≤ c * m := (div_le_iff₀ hm).1 (htDiv.trans_le hc)
  have h := div_le_div_of_nonneg_right (hEnt t ht htm) hV.le
  rw [← sub_div, abs_div, abs_of_pos hV]
  refine h.trans_eq ?_
  change (Cnorm * V * u ^ 3 + Cmoment * V * t ^ 2 / m) / t / V = _
  rw [show (Cnorm * V * u ^ 3 + Cmoment * V * t ^ 2 / m) / t / V =
    Cnorm * (u ^ 3 / t) + Cmoment * (t ^ 2 / m / t) by field_simp [hV.ne', hm.ne', ht.ne'],
    hNorm, hQuad, add_mul]

/-- The balanced entropy parameter belongs to any fixed positive multiple
of the allowed mass window once the dilute scale is sufficiently small. -/
theorem eventually_trialUpper_entropyParameter_admissible {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in l, u i ^ (7 / 8 : ℝ) ≤ c := by
  have h := (Real.continuousAt_rpow_const 0 (7 / 8 : ℝ) (Or.inr (by norm_num))).tendsto.comp hu
  simp only [Real.zero_rpow (by norm_num : (7 / 8 : ℝ) ≠ 0)] at h
  exact ((tendsto_order.1 h).2 c hc).mono (fun _ hi ↦ hi.le)

/-- The pressure, normalization, source and triple costs at fixed cutoff
give a uniform first-order bound. The same constants work for all boxes
at least as large as the healing length and all temperatures in the stated range. -/
theorem exists_trialUpperScales_fixedCutoff {β₀ D q Cnorm Csource Ctriple Cmean : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hq : 0 ≤ q) (hNorm₀ : 0 ≤ Cnorm)
    (hSource₀ : 0 ≤ Csource) (hTriple₀ : 0 ≤ Ctriple) (hMean₀ : 0 ≤ Cmean) :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) {u β d Z Y F : ℝ},
      0 < u → u ≤ 1 → β₀ ≤ β → u ^ (-(1 / 2 : ℝ)) ≤ L.val →
      let m := u ^ (5 / 4 : ℝ)
      let b := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
      let bm := massiveIdealBoxDensity L β m
      0 ≤ d - b → d ≤ D → -Real.log Z ≤ Cnorm * L.val ^ 3 * u ^ 3 →
      |Y - (d - b + bm)| ≤ Cmean * u ^ (7 / 8 : ℝ) →
      F ≤ -((massiveIdealLogPartition L β m / L.val ^ 3) / β) +
        (-Real.log Z / L.val ^ 3) / β +
        (q * u) * (2 * (d - b + bm) ^ 2 - (d - b) ^ 2) + Csource * m + Ctriple * u ^ 4 →
      |Y - d| ≤ C * u ^ (1 / 4 : ℝ) ∧
      F ≤ -(idealContinuumLogPressure β / β) +
        u * (q * localScatteringPolynomial b d + C * u ^ (3 / 16 : ℝ)) := by
  obtain ⟨A, hA, hIdeal⟩ := exists_massiveIdeal_healingLength_standardMass_bounds hβ₀
  let K := 2 * A * (2 * D + A)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let C := A + Cnorm * β₀⁻¹ + q * K + Csource + Ctriple + Cmean
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro L u β d Z Y F hu hu₁ hβ hL m b bm hDisp hd hNorm hMean hFree
  have hβ' : 0 < β := hβ₀.trans_le hβ
  have hV : 0 < L.val ^ 3 := pow_pos L.property 3
  have hd₀ : 0 ≤ d := (mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ'.le _)).trans
    (sub_nonneg.mp hDisp)
  obtain ⟨hPressure, hDensity⟩ := hIdeal L hu hu₁ hβ hL
  have hQuarter₁ : u ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hu.le hu₁ (by norm_num)
  have hMeanRate : u ^ (7 / 8 : ℝ) ≤ u ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num)
  have hQuarter : u ^ (1 / 4 : ℝ) ≤ u ^ (3 / 16 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num)
  have hSquare : u ^ 2 ≤ u ^ (3 / 16 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num)
  have hCube : u ^ 3 ≤ u ^ (3 / 16 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num)
  have hDensity' : |bm - b| ≤ A * u ^ (1 / 4 : ℝ) := hDensity
  have hMean' : |Y - d| ≤ (Cmean + A) * u ^ (1 / 4 : ℝ) := calc
    _ ≤ |Y - (d - b + bm)| + |bm - b| := by
      rw [show Y - d = (Y - (d - b + bm)) + (bm - b) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (hMean.trans (mul_le_mul_of_nonneg_left hMeanRate hMean₀)) hDensity'
  have hPair : 2 * (d - b + bm) ^ 2 - (d - b) ^ 2 ≤
      localScatteringPolynomial b d + K * u ^ (1 / 4 : ℝ) := by
    have hδ : |bm - b| ≤ A := hDensity'.trans ((mul_le_mul_of_nonneg_left hQuarter₁ hA.le).trans_eq (mul_one A))
    have hSecond : |2 * d + (bm - b)| ≤ 2 * D + A := by
      calc
        _ ≤ |2 * d| + |bm - b| := abs_add_le _ _
        _ ≤ _ := by rw [abs_of_nonneg (by positivity : 0 ≤ 2 * d)]; linarith only [hd, hδ]
    have hDiff : 2 * (bm - b) * (2 * d + (bm - b)) ≤ K * u ^ (1 / 4 : ℝ) := calc
      _ ≤ |2 * (bm - b) * (2 * d + (bm - b))| := le_abs_self _
      _ = 2 * |bm - b| * |2 * d + (bm - b)| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 * (A * u ^ (1 / 4 : ℝ))) * (2 * D + A) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hDensity' (by norm_num)) hSecond (abs_nonneg _)
          (mul_nonneg (by norm_num) (mul_nonneg hA.le (Real.rpow_nonneg hu.le _)))
      _ = _ := by dsimp only [K]; ring
    unfold localScatteringPolynomial
    linear_combination hDiff
  have hP : -(massiveIdealLogPartition L β m / L.val ^ 3 / β) ≤
      -(idealContinuumLogPressure β / β) + A * (u * u ^ (3 / 16 : ℝ)) := by
    rw [← trial_rpow_split hu (by norm_num : (19 / 16 : ℝ) = 1 + 3 / 16)]
    have h := (abs_le.mp hPressure).1
    linarith only [h]
  have hZ : (-Real.log Z / L.val ^ 3) / β ≤ (Cnorm * β₀⁻¹) * (u * u ^ (3 / 16 : ℝ)) := calc
    _ ≤ (Cnorm * L.val ^ 3 * u ^ 3 / L.val ^ 3) / β :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hNorm hV.le) hβ'.le
    _ = (Cnorm * β⁻¹) * (u * u ^ 2) := by
      rw [show Cnorm * L.val ^ 3 * u ^ 3 = (Cnorm * u ^ 3) * L.val ^ 3 by ring,
        mul_div_cancel_right₀ _ hV.ne']
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hβ₀ hβ) hNorm₀)
      (mul_le_mul_of_nonneg_left hSquare hu.le) (by positivity) (by positivity)
  have hPair' : (q * u) * (2 * (d - b + bm) ^ 2 - (d - b) ^ 2) ≤
      (q * u) * localScatteringPolynomial b d + (q * K) * (u * u ^ (3 / 16 : ℝ)) := calc
    _ ≤ (q * u) * (localScatteringPolynomial b d + K * u ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hPair (mul_nonneg hq hu.le)
    _ ≤ (q * u) * (localScatteringPolynomial b d + K * u ^ (3 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hQuarter hK))
        (mul_nonneg hq hu.le)
    _ = _ := by ring
  have hSource : Csource * m ≤ Csource * (u * u ^ (3 / 16 : ℝ)) := by
    change Csource * u ^ (5 / 4 : ℝ) ≤ _
    rw [trial_rpow_split hu (by norm_num : (5 / 4 : ℝ) = 1 + 1 / 4)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQuarter hu.le) hSource₀
  have hTriple : Ctriple * u ^ 4 ≤ Ctriple * (u * u ^ (3 / 16 : ℝ)) := by
    rw [show u ^ 4 = u * u ^ 3 by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCube hu.le) hTriple₀
  constructor
  · refine hMean'.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.le _))
    dsimp only [C]
    linarith only [mul_nonneg hNorm₀ (inv_nonneg.2 hβ₀.le), mul_nonneg hq hK, hSource₀, hTriple₀]
  · dsimp only [C]
    nlinarith only [hFree, hP, hZ, hPair', hSource, hTriple,
      mul_nonneg hMean₀ (mul_nonneg hu.le (Real.rpow_nonneg hu.le (3 / 16 : ℝ)))]

/-- A fixed cutoff fits strictly inside every healing-length box in the
dilute limit. The normalized density and free-energy errors simultaneously
fall below any positive tolerances. -/
theorem eventually_trialUpperScales_absorb {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < u i) (D C : ℝ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ i in l, 0 < u i ∧ u i ≤ 1 ∧ C * u i ^ (1 / 4 : ℝ) ≤ δ ∧
      C * u i ^ (3 / 16 : ℝ) ≤ ε ∧
      ∀ L : SideLength, u i ^ (-(1 / 2 : ℝ)) ≤ L.val → D * u i < L.val / 2 := by
  have hPow (r : ℝ) (hr : 0 < r) : Tendsto (fun i ↦ C * u i ^ r) l (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.comp hu
    simpa only [Function.comp_apply, Real.zero_rpow hr.ne', mul_zero] using h.const_mul C
  have hCut : Tendsto (fun i ↦ (2 * D) * u i) l (𝓝 0) := by simpa using hu.const_mul (2 * D)
  filter_upwards [hpos, (tendsto_order.1 hu).2 1 zero_lt_one,
    (tendsto_order.1 (hPow (1 / 4) (by norm_num))).2 δ hδ,
    (tendsto_order.1 (hPow (3 / 16) (by norm_num))).2 ε hε,
    (tendsto_order.1 hCut).2 1 zero_lt_one] with i hi hi₁ hiδ hiε hiCut
  refine ⟨hi, hi₁.le, hiδ.le, hiε.le, fun L hL ↦ ?_⟩
  have hHeal : 1 ≤ u i ^ (-(1 / 2 : ℝ)) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hi hi₁.le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  linarith only [hiCut, hHeal.trans hL]

/-- The bounded-potential and enlarged hard-sphere cutoffs can both be
fixed with any prescribed positive excess in their scattering cost. -/
theorem exists_trialUpperScales_cutoff (hardSphere : Bool) {Dmin ε : ℝ} (hε : 0 < ε) :
    ∃ lam D₁ : ℝ, (if hardSphere then 1 < lam else lam = 1) ∧
      Dmin < D₁ ∧ lam < D₁ ∧ lam / (1 - lam / D₁) ∈ Icc 1 (1 + ε) := by
  let lam := if hardSphere then 1 + ε / 2 else 1
  have hLam : 1 ≤ lam := by
    cases hardSphere
    · simp [lam]
    · simp [lam]; linarith
  have hExcess : lam < 1 + ε := by
    cases hardSphere <;> simp [lam] <;> linarith
  obtain ⟨D₁, hDmin, hD₁, hCost⟩ := exists_scatteringTrialCutoff hLam hExcess
  refine ⟨lam, D₁, ?_, hDmin, hD₁, hCost⟩
  cases hardSphere
  · simp [lam]
  · simp [lam]; linarith

/-- The fixed-cutoff physical estimates with the filtered kinetic baseline
canceled give the approximate-density trial input for canonical interpolation. -/
theorem exists_trialUpperScales_hasFockDensityUpperBound {β₀ D q Cnorm Ctriple Cmean : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hq : 0 ≤ q) (hNorm₀ : 0 ≤ Cnorm)
    (hTriple₀ : 0 ≤ Ctriple) (hMean₀ : 0 ≤ Cmean) :
    ∃ C > (0 : ℝ), ∀ (v : Interaction) {u β d δ ε : ℝ} (hβ : β₀ ≤ β),
      0 < u → u ≤ 1 → C * u ^ (1 / 4 : ℝ) ≤ δ → C * u ^ (3 / 16 : ℝ) ≤ ε →
      let c := rescaledKineticCoefficient
      let T : Temperature := ⟨(β * c)⁻¹, inv_pos.2 (mul_pos (hβ₀.trans_le hβ) rescaledKineticCoefficient_pos)⟩
      let m := u ^ (5 / 4 : ℝ)
      let b := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
      0 ≤ d - b → d ≤ D →
      (∀ R : ℝ, ∃ (L : SideLength) (s : FockSpectralTrial L v) (Z : ℝ),
        let bm := massiveIdealBoxDensity L β m
        R ≤ L.val ∧ u ^ (-(1 / 2 : ℝ)) ≤ L.val ∧ Summable s.weightedSectorEnergy ∧
        -Real.log Z ≤ Cnorm * L.val ^ 3 * u ^ 3 ∧
        |s.meanParticles / L.val ^ 3 - (d - b + bm)| ≤ Cmean * u ^ (7 / 8 : ℝ) ∧
        s.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 ≤ -(massiveIdealLogPartition L β m / L.val ^ 3 / β) +
          (-Real.log Z / L.val ^ 3) / β +
          (q * u) * (2 * (d - b + bm) ^ 2 - (d - b) ^ 2) + Ctriple * u ^ 4) →
      HasFockDensityUpperBound v T d δ
        ((-(idealContinuumLogPressure β / β) + u * (q * localScatteringPolynomial b d + ε)) / c) := by
  obtain ⟨C, hC, hBounds⟩ := exists_trialUpperScales_fixedCutoff hβ₀ hD hq hNorm₀
    (le_refl (0 : ℝ)) hTriple₀ hMean₀
  refine ⟨C, hC, ?_⟩
  intro v u β d δ ε hβ hu hu₁ hδ hε c T m b hDisp hd hTrials R
  obtain ⟨L, s, Z, hL, hHeal, hE, hZ, hMean, hF⟩ := hTrials R
  obtain ⟨hDensity, hFree⟩ := hBounds L hu hu₁ hβ hHeal hDisp hd hZ hMean
    (by simpa only [zero_mul, add_zero] using hF)
  have hFree' := hFree.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hε) hu.le))
  refine ⟨L, s, hL, hE, hDensity.trans hδ, ?_⟩
  have hc : 0 < c := rescaledKineticCoefficient_pos
  apply (le_div_iff₀ hc).2
  calc
    _ = s.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 := by
      unfold FockSpectralTrial.rescaledFreeEnergy
      change s.freeEnergy T / L.val ^ 3 * c = c * s.freeEnergy T / L.val ^ 3
      ring
    _ ≤ _ := hFree'

end
end BoseEinstein
