import BoseEinstein.ExchangeFillingCanonicalAverageWave
import BoseEinstein.PhysicalScatteringLengthPositive
import BoseEinstein.TrialUpperScales

/-! Stationary physical upper trials on every auxiliary healing-size torus. -/
namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

set_option maxHeartbeats 1800000 in
/-- Interacting upper trial on the prescribed finite torus. Replacing each
number sector by its canonical Gibbs state preserves number and improves
free energy while giving translation-invariant spatial means. -/
theorem exists_exchangeFilling_auxiliaryTrial_fixedCutoff
    {βstar Dmax lam R q : ℝ} (hβstar : 0 < βstar) (hDmax : 0 ≤ Dmax)
    (hlam : 1 < lam) (hlamR : lam < R) (hq : lam / (1 - lam / R) < q) :
    ∃ C > (0 : ℝ), ∀ (H : SideLength) (v : Interaction) {β d : ℝ} (hβ : βstar ≤ β),
      let u := v.scatteringLength
      0 < u → u ≤ 1 → u ^ (-(1 / 2 : ℝ)) ≤ H.val → R * u < H.val / 2 →
      4 * u ^ (7 / 8 : ℝ) ≤ βstar → confinementRange v ≤ R * u →
      let b := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
      b ≤ d → d ≤ Dmax →
      ∃ s : FockSpectralTrial H v,
        s.translationInvariantSpatialMeans ∧ Summable s.weightedSectorEnergy ∧
        |s.meanParticles / H.val ^ 3 - d| ≤ C * u ^ (1 / 4 : ℝ) ∧
        (s.rescaledFreeEnergy (hβstar.trans_le hβ) / H.val ^ 3 + idealContinuumLogPressure β / β) / u ≤
          q * localScatteringPolynomial b d + C * u ^ (3 / 16 : ℝ) := by
  obtain ⟨Cideal, hCideal, hIdeal⟩ := exists_massiveIdeal_healingLength_standardMass_bounds hβstar
  let B := Dmax + Cideal
  let A := 4 * Real.pi * R ^ 2 + 1
  let Cnorm := 4 * Real.pi * B ^ 2 * R ^ 3
  let Ctriple := rescaledKineticCoefficient * (64 * (Dmax ^ 3 + 6 * B ^ 3) * A ^ 2)
  let Cmean := Cnorm + (8 * B / βstar + B)
  have hlam₀ : 0 < lam := zero_lt_one.trans hlam
  have hR : 0 < R := hlam₀.trans hlamR
  have hB : 0 ≤ B := add_nonneg hDmax hCideal.le
  have hDenom : 0 < 1 - lam / R := sub_pos.mpr ((div_lt_one hR).2 hlamR)
  have hq₀ : 0 ≤ q := ((div_pos hlam₀ hDenom).trans hq).le
  have hqBounded : 1 / (1 - 1 / R) < q := by
    have hDenom' : 1 - lam / R ≤ 1 - 1 / R :=
      sub_le_sub_left (div_le_div_of_nonneg_right hlam.le hR.le) _
    exact ((div_le_div_of_nonneg_left zero_le_one hDenom hDenom').trans
      (div_le_div_of_nonneg_right hlam.le hDenom.le)).trans_lt hq
  have hNorm : 0 ≤ Cnorm := by dsimp [Cnorm]; positivity
  have hTriple : 0 ≤ Ctriple := by
    have := rescaledKineticCoefficient_pos
    dsimp [Ctriple]
    positivity
  have hMean : 0 ≤ Cmean := by dsimp [Cmean]; positivity
  obtain ⟨C, hC, hScale⟩ :=
    exists_trialUpperScales_fixedCutoff hβstar hDmax hq₀ hNorm (le_refl (0 : ℝ)) hTriple hMean
  refine ⟨C, hC, ?_⟩
  intro H v β d hβ u hu hu₁ hH hFits hSmall hRange b hb hd
  let D := d - b
  let bm := massiveIdealBoxDensity H β (u ^ (5 / 4 : ℝ))
  let V := H.val ^ 3
  have hβ₀ : 0 < β := hβstar.trans_le hβ
  have hV : 0 < V := pow_pos H.property _
  have hD : 0 ≤ D := sub_nonneg.mpr hb
  have hb₀ : 0 ≤ b := mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ₀.le _)
  have hDmax' : D ≤ Dmax := (sub_le_self _ hb₀).trans hd
  have hCap : D + bm ≤ B := by
    have hDiff : bm - b ≤ Cideal * u ^ (1 / 4 : ℝ) := (abs_le.mp (hIdeal H hu hu₁ hβ hH).2).2
    have hPow : u ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hu.le hu₁ (by norm_num)
    have hErr := mul_le_mul_of_nonneg_left hPow hCideal.le
    dsimp only [B, D]
    linarith only [hDiff, hErr, hd]
  obtain ⟨t, hTE, hTN, hTF⟩ : ∃ t : FockSpectralTrial H v,
      Summable t.weightedSectorEnergy ∧
      |t.meanParticles / V - (D + bm)| ≤ Cmean * u ^ (7 / 8 : ℝ) ∧
      t.rescaledFreeEnergy hβ₀ / V ≤ -(massiveIdealLogPartition H β (u ^ (5 / 4 : ℝ)) / V / β) +
        Cnorm * u ^ 3 / β + (q * u) * localScatteringPolynomial bm (D + bm) +
        rescaledKineticCoefficient * (64 * (D ^ 3 + 6 * B ^ 3) * A ^ 2) * u ^ 4 := by
    cases v with
    | bounded w =>
      exact exists_trialUpper_bounded_le H w hβstar hβ hD hu hu₁ hSmall hRange hFits hqBounded hCap
    | hardSphere a =>
      obtain ⟨t, htE, htN, htF⟩ := exists_trialUpper_hardSphere_le H hβstar hβ hu hu₁ hSmall hD
        hlam hlamR hFits hq hCap
      have hA : 4 * Real.pi * lam * R + 1 ≤ A := by
        unfold A
        rw [pow_two, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlamR.le (by positivity)) hR.le) le_rfl
      have hA₀ : 0 ≤ 4 * Real.pi * lam * R + 1 := by positivity
      have hCost : rescaledKineticCoefficient * (64 * (D ^ 3 + 6 * B ^ 3) *
          (4 * Real.pi * lam * R + 1) ^ 2) ≤
          rescaledKineticCoefficient * (64 * (D ^ 3 + 6 * B ^ 3) * A ^ 2) := by
        have := rescaledKineticCoefficient_pos
        gcongr
      exact ⟨t, htE, htN, htF.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCost (pow_nonneg hu.le _)))⟩
  obtain ⟨s, hStat, hSE, hSN, hSF⟩ :=
    exists_exchangeFilling_translationInvariantAverage_rescaled hβ₀ ({()} : Finset Unit)
      (Finset.singleton_nonempty ()) (fun _ ↦ t) (fun _ _ ↦ hTE)
  simp only [Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_singleton] at hSN hSF
  let Z := Real.exp (-(Cnorm * V * u ^ 3))
  have hLog : -Real.log Z = Cnorm * V * u ^ 3 := by simp [Z]
  have hLogDiv : -Real.log Z / V = Cnorm * u ^ 3 := by
    rw [hLog, mul_comm Cnorm V, mul_assoc, mul_div_cancel_left₀ _ hV.ne']
  have hBound : rescaledKineticCoefficient * (64 * (D ^ 3 + 6 * B ^ 3) * A ^ 2) ≤ Ctriple := by
    dsimp only [Ctriple]
    have := rescaledKineticCoefficient_pos
    gcongr
  have hFree₀ := (div_le_div_of_nonneg_right hSF hV.le).trans hTF
  have hFree := hFree₀.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hBound (pow_nonneg hu.le 4)))
  have hInput : s.rescaledFreeEnergy hβ₀ / V ≤ -(massiveIdealLogPartition H β (u ^ (5 / 4 : ℝ)) / V / β) +
      (-Real.log Z / V) / β + (q * u) * (2 * (d - b + bm) ^ 2 - (d - b) ^ 2) +
      0 * u ^ (5 / 4 : ℝ) + Ctriple * u ^ 4 := by
    rw [hLogDiv, zero_mul, add_zero]
    unfold localScatteringPolynomial at hFree
    simpa only [D, add_sub_cancel_right] using hFree
  obtain ⟨hNumber, hEnergy⟩ := hScale H hu hu₁ hβ hH hD hd hLog.le
    (hSN.symm ▸ hTN) hInput
  refine ⟨s, hStat, hSE, hNumber, (div_le_iff₀ hu).mpr ?_⟩
  linarith only [hEnergy]

/-- The hard-sphere specialization on a given healing-size auxiliary torus. -/
theorem exists_exchangeFilling_auxiliaryHardSphereTrial_fixedCutoff
    {βstar Dmax lam R q : ℝ} (hβstar : 0 < βstar) (hDmax : 0 ≤ Dmax)
    (hlam : 1 < lam) (hlamR : lam < R) (hq : lam / (1 - lam / R) < q) :
    ∃ C > (0 : ℝ), ∀ (H : SideLength) {u β d : ℝ} (hβ : βstar ≤ β) (hu : 0 < u),
      u ≤ 1 → u ^ (-(1 / 2 : ℝ)) ≤ H.val → R * u < H.val / 2 → 4 * u ^ (7 / 8 : ℝ) ≤ βstar →
      let b := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
      b ≤ d → d ≤ Dmax →
      ∃ s : FockSpectralTrial H (.hardSphere ⟨u, hu⟩),
        s.translationInvariantSpatialMeans ∧ Summable s.weightedSectorEnergy ∧
        |s.meanParticles / H.val ^ 3 - d| ≤ C * u ^ (1 / 4 : ℝ) ∧
        (s.rescaledFreeEnergy (hβstar.trans_le hβ) / H.val ^ 3 + idealContinuumLogPressure β / β) / u ≤
          q * localScatteringPolynomial b d + C * u ^ (3 / 16 : ℝ) := by
  obtain ⟨C, hC, hTrial⟩ := exists_exchangeFilling_auxiliaryTrial_fixedCutoff hβstar hDmax hlam hlamR hq
  refine ⟨C, hC, ?_⟩
  intro H u β d hβ hu hu₁ hH hFits hSmall b hb hd
  have hR : 1 ≤ R := (le_of_lt hlam).trans hlamR.le
  exact hTrial H (.hardSphere ⟨u, hu⟩) hβ hu hu₁ hH hFits hSmall
    (by change u ≤ R * u; nlinarith only [mul_nonneg (sub_nonneg.mpr hR) hu.le]) hb hd

/-- In either temperature regime, a stationary density-one trial meets any
fixed scattering and density tolerances simultaneously on every healing-size
auxiliary torus. -/
theorem eventually_exchangeFilling_auxiliaryTrial
    {ι : Type*} {l : Filter ι} (v : ι → Interaction) (β : ι → ℝ)
    (hβpos : ∀ i, 0 < β i) {βstar δ ε : ℝ} (hβstar : 0 < βstar)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hu : Tendsto (fun i ↦ (v i).scatteringLength) l (𝓝 0))
    {R₀ : ℝ} (hRange : ∀ᶠ i in l, confinementRange (v i) ≤ R₀ * (v i).scatteringLength)
    (hTemp : ∀ᶠ i in l, βstar ≤ β i ∧ zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)) ≤ 1) :
    ∀ᶠ i in l, ∀ H : SideLength, (v i).scatteringLength ^ (-(1 / 2 : ℝ)) ≤ H.val →
      ∃ s : FockSpectralTrial H (v i),
        s.translationInvariantSpatialMeans ∧ Summable s.weightedSectorEnergy ∧
        |s.meanParticles / H.val ^ 3 - 1| ≤ δ ∧
        (s.rescaledFreeEnergy (hβpos i) / H.val ^ 3 + idealContinuumLogPressure (β i) / β i) /
          (v i).scatteringLength ≤
          localScatteringPolynomial (zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))) 1 + ε := by
  let q := 1 + ε / 4
  obtain ⟨lam, R, hLam, hGrowth, hR, hCost⟩ :=
    exists_trialUpperScales_cutoff true (Dmin := R₀) (show 0 < ε / 8 by positivity)
  have hq : lam / (1 - lam / R) < q := hCost.2.trans_lt (by dsimp [q]; linarith)
  obtain ⟨C, _, hTrial⟩ :=
    exists_exchangeFilling_auxiliaryTrial_fixedCutoff hβstar zero_le_one hLam hR hq
  have hSmall := eventually_trialUpper_entropyParameter_admissible hu
    (show 0 < βstar / 4 by positivity)
  have hPos : ∀ᶠ i in l, 0 < (v i).scatteringLength :=
    Eventually.of_forall fun i ↦ (v i).scatteringLength_pos
  have hScale := eventually_trialUpperScales_absorb hu hPos R C hδ (half_pos hε)
  filter_upwards [hTemp, hSmall, hScale, hRange] with i hTi hSi hSc hRi H hH
  obtain ⟨hi, hi₁, hiδ, hiε, hFit⟩ := hSc
  have hS : 4 * (v i).scatteringLength ^ (7 / 8 : ℝ) ≤ βstar := by
    change (v i).scatteringLength ^ (7 / 8 : ℝ) ≤ βstar / 4 at hSi
    linarith only [hSi]
  obtain ⟨s, hStat, hE, hMean, hFree⟩ :=
    hTrial H (v i) hTi.1 hi hi₁ hH (hFit H hH) hS
      (hRi.trans (mul_le_mul_of_nonneg_right hGrowth.le hi.le)) hTi.2 le_rfl
  refine ⟨s, hStat, hE, hMean.trans hiδ, hFree.trans ?_⟩
  let J := localScatteringPolynomial (zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))) 1
  have hJ : J ≤ 2 := by
    dsimp only [J, localScatteringPolynomial]
    norm_num only [one_pow, mul_one]
    exact sub_le_self _ (sq_nonneg _)
  have hExtra := mul_le_mul_of_nonneg_left hJ (show 0 ≤ ε / 4 by positivity)
  change q * J + C * (v i).scatteringLength ^ (3 / 16 : ℝ) ≤ J + ε
  dsimp only [q]
  linarith only [hiε, hExtra]

/-- Ordered density-one trials for hard spheres. -/
theorem eventually_exchangeFilling_auxiliaryHardSphereTrial
    {ι : Type*} {l : Filter ι} (a : ι → SideLength) (β : ι → ℝ)
    (hβpos : ∀ i, 0 < β i) {βstar δ ε : ℝ} (hβstar : 0 < βstar)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hu : Tendsto (fun i ↦ (a i).val) l (𝓝 0))
    (hTemp : ∀ᶠ i in l, βstar ≤ β i ∧ zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)) ≤ 1) :
    ∀ᶠ i in l, ∀ H : SideLength, (a i).val ^ (-(1 / 2 : ℝ)) ≤ H.val →
      ∃ s : FockSpectralTrial H (.hardSphere (a i)),
        s.translationInvariantSpatialMeans ∧ Summable s.weightedSectorEnergy ∧
        |s.meanParticles / H.val ^ 3 - 1| ≤ δ ∧
        (s.rescaledFreeEnergy (hβpos i) / H.val ^ 3 + idealContinuumLogPressure (β i) / β i) / (a i).val ≤
          localScatteringPolynomial (zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))) 1 + ε := by
  exact eventually_exchangeFilling_auxiliaryTrial (fun i ↦ .hardSphere (a i)) β hβpos hβstar hδ hε hu
    (R₀ := 1) (Eventually.of_forall fun i ↦ by change (a i).val ≤ 1 * (a i).val; rw [one_mul]) hTemp

end
end BoseEinstein
