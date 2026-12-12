import BoseEinstein.TrialUpperPhysicalSpatialBridge
import BoseEinstein.TrialUpperScales
import BoseEinstein.SharpFreeEnergyDensityInterpolationCanonical

/-! Physical Fock trials and their sharp canonical upper bound. -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The scattering length in the native units of a canonical interaction. -/
def Interaction.scatteringLength : Interaction → ℝ
  | .bounded w => w.scatteringLength
  | .hardSphere a => a.val

set_option maxHeartbeats 1800000 in
/-- The physical trials give the approximate-density upper estimate in
arbitrarily large boxes for either interaction. The scattering cutoff
is fixed before the box and dilute limits. -/
theorem exists_trialUpper_physical_hasFockDensityUpperBound {β₀ Dmax lam R₁ q : ℝ}
    (hβ₀ : 0 < β₀) (hDmax : 0 ≤ Dmax) (hlam : 1 < lam) (hlamR : lam < R₁)
    (hq : lam / (1 - lam / R₁) < q) :
    ∃ C > (0 : ℝ), ∀ (v : Interaction) {β d δ ε : ℝ} (hβ : β₀ ≤ β),
      let u := v.scatteringLength
      let b := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
      let c := rescaledKineticCoefficient
      let T : Temperature := ⟨(β * c)⁻¹, inv_pos.2 (mul_pos (hβ₀.trans_le hβ) rescaledKineticCoefficient_pos)⟩
      0 < u → u ≤ 1 → 4 * u ^ (7 / 8 : ℝ) ≤ β₀ → confinementRange v ≤ R₁ * u →
      C * u ^ (1 / 4 : ℝ) ≤ δ → C * u ^ (3 / 16 : ℝ) ≤ ε → 0 ≤ d - b → d ≤ Dmax →
      HasFockDensityUpperBound v T d δ
        ((-(idealContinuumLogPressure β / β) + u * (q * localScatteringPolynomial b d + ε)) / c) := by
  obtain ⟨Cideal, hCideal, hIdeal⟩ := exists_massiveIdeal_healingLength_standardMass_bounds hβ₀
  let B := Dmax + Cideal
  let A := 4 * Real.pi * R₁ ^ 2 + 1
  let Cnorm := 4 * Real.pi * B ^ 2 * R₁ ^ 3
  let Ctriple := rescaledKineticCoefficient * (64 * (Dmax ^ 3 + 6 * B ^ 3) * A ^ 2)
  let Cmean := Cnorm + (8 * B / β₀ + B)
  have hlam₀ : 0 < lam := zero_lt_one.trans hlam
  have hR₁ : 0 < R₁ := hlam₀.trans hlamR
  have hB : 0 ≤ B := add_nonneg hDmax hCideal.le
  have hSub : 0 < 1 - lam / R₁ := sub_pos.2 ((div_lt_one hR₁).2 hlamR)
  have hq₀ : 0 ≤ q := ((div_pos hlam₀ hSub).trans hq).le
  have hqBounded : 1 / (1 - 1 / R₁) < q := by
    have hD : 1 - lam / R₁ ≤ 1 - 1 / R₁ :=
      sub_le_sub_left (div_le_div_of_nonneg_right hlam.le hR₁.le) _
    exact ((div_le_div_of_nonneg_left zero_le_one hSub hD).trans
      (div_le_div_of_nonneg_right hlam.le hSub.le)).trans_lt hq
  have hc : 0 ≤ rescaledKineticCoefficient := rescaledKineticCoefficient_pos.le
  have hNorm : 0 ≤ Cnorm := by unfold Cnorm; positivity
  have hTriple : 0 ≤ Ctriple := by unfold Ctriple A; positivity
  have hMean : 0 ≤ Cmean := by unfold Cmean; positivity
  obtain ⟨C, hC, hScale⟩ := exists_trialUpperScales_hasFockDensityUpperBound hβ₀ hDmax
    hq₀ hNorm hTriple hMean
  refine ⟨C, hC, ?_⟩
  intro v β d δ ε hβ u b c T hu hu₁ hSmall hRange hδ hε hDisp hd
  apply hScale v hβ hu hu₁ hδ hε hDisp hd
  intro R
  let S := max R (max (u ^ (-(1 / 2 : ℝ))) (2 * R₁ * u + 1))
  let L : SideLength := ⟨max 1 S, zero_lt_one.trans_le (le_max_left _ _)⟩
  have hSide : S ≤ L.val := le_max_right _ _
  have hRL : R ≤ L.val := (le_max_left _ _).trans hSide
  have hHeal : u ^ (-(1 / 2 : ℝ)) ≤ L.val :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hSide
  have hFits : R₁ * u < L.val / 2 := by
    have h := ((le_max_right (u ^ (-(1 / 2 : ℝ))) (2 * R₁ * u + 1)).trans (le_max_right R _)).trans hSide
    linarith only [h]
  let m := u ^ (5 / 4 : ℝ)
  let bm := massiveIdealBoxDensity L β m
  let V := L.val ^ 3
  let D := d - b
  have hV : 0 < V := pow_pos L.property _
  have hD : 0 ≤ D := hDisp
  have hDle : D ≤ Dmax := (sub_le_self _ (mul_nonneg zetaThreeHalves_pos.le
    (Real.rpow_nonneg (hβ₀.trans_le hβ).le _))).trans hd
  have hCap : D + bm ≤ B := by
    have hDiff : bm - b ≤ Cideal * u ^ (1 / 4 : ℝ) :=
      ((abs_le.1 (hIdeal L hu hu₁ hβ hHeal).2).2)
    have hPow := Real.rpow_le_one hu.le hu₁ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hSmall' := mul_le_mul_of_nonneg_left hPow hCideal.le
    unfold D B
    linarith only [hDiff, hSmall', hd]
  obtain ⟨s, hE, hN, hF⟩ : ∃ s : FockSpectralTrial L v,
      Summable s.weightedSectorEnergy ∧
      |s.meanParticles / V - (D + bm)| ≤ Cmean * u ^ (7 / 8 : ℝ) ∧
      s.rescaledFreeEnergy (hβ₀.trans_le hβ) / V ≤ -(massiveIdealLogPartition L β m / V / β) +
        Cnorm * u ^ 3 / β + (q * u) * localScatteringPolynomial bm (D + bm) + Ctriple * u ^ 4 := by
    cases v with
    | bounded w =>
      obtain ⟨s, hE, hN, hF⟩ := exists_trialUpper_bounded_le L w hβ₀ hβ hD hu hu₁ hSmall
        hRange hFits hqBounded hCap
      refine ⟨s, hE, hN, hF.trans ?_⟩
      have hC : rescaledKineticCoefficient * (64 * (D ^ 3 + 6 * B ^ 3) * A ^ 2) ≤ Ctriple := by
        unfold Ctriple
        gcongr
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hC (pow_nonneg hu.le _))
    | hardSphere a =>
      obtain ⟨s, hE, hN, hF⟩ := exists_trialUpper_hardSphere_le L hβ₀ hβ hu hu₁ hSmall hD
        hlam hlamR hFits hq hCap
      refine ⟨s, hE, hN, hF.trans ?_⟩
      have hA : 4 * Real.pi * lam * R₁ + 1 ≤ A := by
        unfold A
        rw [pow_two, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlamR.le (by positivity)) hR₁.le) le_rfl
      have hA₀ : 0 ≤ 4 * Real.pi * lam * R₁ + 1 := by positivity
      have hC : rescaledKineticCoefficient * (64 * (D ^ 3 + 6 * B ^ 3) *
          (4 * Real.pi * lam * R₁ + 1) ^ 2) ≤ Ctriple := by
        unfold Ctriple
        gcongr
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hC (pow_nonneg hu.le _))
  -- `TrialUpperScales` takes the logarithmic cost in undivided units.
  let Z := Real.exp (-(Cnorm * V * u ^ 3))
  have hLog : -Real.log Z = Cnorm * V * u ^ 3 := by simp [Z]
  refine ⟨L, s, Z, hRL, hHeal, hE, hLog.le, hN, ?_⟩
  rw [hLog, show Cnorm * V * u ^ 3 / V = Cnorm * u ^ 3 by
    rw [mul_comm Cnorm V, mul_assoc, mul_div_cancel_left₀ _ hV.ne']]
  simpa only [localScatteringPolynomial, add_sub_cancel_right] using hF

set_option maxHeartbeats 1250000 in
/-- The physical trial family provides the sharp approximate-density upper
bounds at all fixed density offsets above the ideal critical density. -/
theorem hasLocalFockDensityUpperBounds_physical {ι : Type*} {l : Filter ι}
    (v : ι → Interaction) (β d : ι → ℝ) (hβPos : ∀ i, 0 < β i)
    {β₀ b₀ d₀ η Rmax : ℝ} (hβ₀ : 0 < β₀) (hβ : ∀ᶠ i in l, β₀ ≤ β i)
    (hu : Tendsto (fun i ↦ (v i).scatteringLength) l (𝓝 0))
    (huPos : ∀ᶠ i in l, 0 < (v i).scatteringLength)
    (hRange : ∀ᶠ i in l, confinementRange (v i) ≤ Rmax * (v i).scatteringLength)
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))) l (𝓝 b₀))
    (hd : Tendsto d l (𝓝 d₀)) (hWindow : η ≤ d₀ - b₀) :
    let c := rescaledKineticCoefficient
    let T (i : ι) : Temperature := ⟨(β i * c)⁻¹, inv_pos.2 (mul_pos (hβPos i) rescaledKineticCoefficient_pos)⟩
    let b (i : ι) := zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))
    let P (i : ι) := (idealContinuumLogPressure (β i) / β i) / c
    HasLocalFockDensityUpperBounds l v T (fun i ↦ (v i).scatteringLength / c) b P d η := by
  intro c T b P
  let u (i : ι) := (v i).scatteringLength
  let Dmax := max 0 (d₀ + η + 1)
  apply hasLocalFockDensityUpperBounds_of_near_unit_prefactor
    (huPos.mono fun _ h ↦ div_pos h rescaledKineticCoefficient_pos) hb hd
  intro κ hκ
  have hε : 0 < (κ - 1) / 2 := half_pos (sub_pos.2 hκ)
  obtain ⟨lam, R₁, hlam, hRmax, hlamR, hCost⟩ :=
    exists_trialUpperScales_cutoff true (Dmin := Rmax) hε
  have hq : lam / (1 - lam / R₁) < κ := hCost.2.trans_lt (by linarith only [hκ])
  obtain ⟨C, _, hTrial⟩ := exists_trialUpper_physical_hasFockDensityUpperBound hβ₀
    (le_max_left 0 _) hlam hlamR hq
  refine ⟨κ, ⟨hκ.le, le_rfl⟩, ?_⟩
  intro t ht δ hδ ε' hε'
  have hDt : d₀ + t < Dmax := (show d₀ + t < d₀ + η + 1 by linarith only [ht.2]).trans_le
    (le_max_right _ _)
  have hShift : 0 < d₀ + t - b₀ := by linarith only [ht.1, hWindow]
  have hTarget := hd.add (tendsto_const_nhds (x := t))
  have hDisp := (tendsto_order.1 (hTarget.sub hb)).1 0 hShift
  have hNear := (tendsto_order.1 hTarget).2 Dmax hDt
  have hSmall := eventually_trialUpper_entropyParameter_admissible hu (div_pos hβ₀ (by norm_num : (0 : ℝ) < 4))
  filter_upwards [hβ, hRange, hDisp, hNear, hSmall,
    eventually_trialUpperScales_absorb hu huPos R₁ C hδ hε']
    with i hβi hRi hDi hNi hSi ⟨hi, hi₁, hiδ, hiε, _⟩
  have hFit := hRi.trans (mul_le_mul_of_nonneg_right hRmax.le hi.le)
  have hS : 4 * u i ^ (7 / 8 : ℝ) ≤ β₀ := by change u i ^ (7 / 8 : ℝ) ≤ β₀ / 4 at hSi; linarith
  have h := hTrial (v i) hβi hi hi₁ hS hFit hiδ hiε hDi.le hNi.le
  change HasFockDensityUpperBound (v i) (T i) (d i + t) δ
    ((-(idealContinuumLogPressure (β i) / β i) + u i * (κ * localScatteringPolynomial (b i) (d i + t) + ε')) / c) at h
  rw [show (-(idealContinuumLogPressure (β i) / β i) + u i * (κ * localScatteringPolynomial (b i) (d i + t) + ε')) / c =
    -P i + u i / c * (κ * localScatteringPolynomial (b i) (d i + t) + ε') by unfold P; ring] at h
  exact h

/-- The interaction range assumption implies the packing conditions used
in the canonical thermodynamic interpolation. -/
theorem eventually_canonicalPacking_of_scatteringRange {ι : Type*} {l : Filter ι}
    (v : ι → Interaction) {Rmax D : ℝ}
    (hu : Tendsto (fun i ↦ (v i).scatteringLength) l (𝓝 0))
    (hRange : ∀ᶠ i in l, confinementRange (v i) ≤ Rmax * (v i).scatteringLength) :
    ∀ᶠ i in l, CanonicalPacking (v i) D := by
  let r (i : ι) := confinementRange (v i)
  have hU : Tendsto (fun i ↦ Rmax * (v i).scatteringLength) l (𝓝 0) := by
    simpa only [mul_zero] using hu.const_mul Rmax
  have hR : Tendsto r l (𝓝 0) := squeeze_zero'
    (Eventually.of_forall fun i ↦ (confinementRange_pos (v i)).le) hRange hU
  have hBound : Tendsto (fun i ↦ 54 * (2 * r i) ^ 3 * D) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_pow (by decide : (3 : ℕ) ≠ 0)] using
      (((hR.const_mul 2).pow 3).const_mul 54).mul_const D
  have hSphere : Tendsto (fun i ↦ (8 * D) * (20 * r i) ^ 3) l (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)] using
      ((hR.const_mul 20).pow 3).const_mul (8 * D)
  filter_upwards [(tendsto_order.1 hBound).2 1 zero_lt_one, (tendsto_order.1 hSphere).2 1 zero_lt_one]
    with i hiB hiS
  have hi : 0 < r i := confinementRange_pos (v i)
  cases h : v i with
  | bounded w =>
    refine ⟨2 * r i, ?_, hiB.le⟩
    rw [← h]
    change r i < 2 * r i
    linarith only [hi]
  | hardSphere a =>
    have hr : r i = a.val := by unfold r; rw [h]; rfl
    simpa only [CanonicalPacking, hr] using hiS.le

set_option maxHeartbeats 1000000 in
/-- Sharp upper bound at the exact canonical density, following the
thermodynamic comparison at two fixed supercritical offsets. -/
theorem eventually_trialUpper_canonicalBulkFreeEnergy_le {ι : Type*} {l : Filter ι}
    (v : ι → Interaction) (β d : ι → ℝ) (hβPos : ∀ i, 0 < β i)
    {β₀ b₀ d₀ η Rmax : ℝ} (hβ₀ : 0 < β₀) (hβ : ∀ᶠ i in l, β₀ ≤ β i)
    (hu : Tendsto (fun i ↦ (v i).scatteringLength) l (𝓝 0))
    (huPos : ∀ᶠ i in l, 0 < (v i).scatteringLength)
    (hRange : ∀ᶠ i in l, confinementRange (v i) ≤ Rmax * (v i).scatteringLength)
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))) l (𝓝 b₀))
    (hd : Tendsto d l (𝓝 d₀)) (hd₀ : 0 < d₀) (hη : 0 < η) (hWindow : η ≤ d₀ - b₀)
    {ε : ℝ} (hε : 0 < ε) :
    let c := rescaledKineticCoefficient
    let T (i : ι) : Temperature := ⟨(β i * c)⁻¹, inv_pos.2 (mul_pos (hβPos i) rescaledKineticCoefficient_pos)⟩
    let b (i : ι) := zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))
    ∀ᶠ i in l, (c * canonicalBulkFreeEnergy (v i) (T i) (d i) + idealContinuumLogPressure (β i) / β i) /
      (v i).scatteringLength ≤ localScatteringPolynomial (b i) (d i) + ε := by
  intro c T b
  let D := d₀ + 1
  have hPack := eventually_canonicalPacking_of_scatteringRange v (D := D) hu hRange
  have hRange' := hPack.mono fun _ h ↦ h.exists_bulk_range
  have hTrials := hasLocalFockDensityUpperBounds_physical v β d hβPos hβ₀ hβ hu huPos hRange hb hd hWindow
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have h := eventually_scaled_canonicalBulkFreeEnergy_le_of_fockDensityUpperBounds hη
    (show d₀ ∈ Ioo 0 D from ⟨hd₀, lt_add_one _⟩)
    (huPos.mono (fun _ hi ↦ div_pos hi hc)) hb hd hRange' hTrials hε
  filter_upwards [h, huPos] with i hi hui
  change (canonicalBulkFreeEnergy (v i) (T i) (d i) + (idealContinuumLogPressure (β i) / β i) / c) /
    ((v i).scatteringLength / c) ≤ localScatteringPolynomial (b i) (d i) + ε at hi
  convert hi using 1
  field_simp [hc.ne', hui.ne']


end
end BoseEinstein
