import BoseEinstein.FockSpectralComparison
import BoseEinstein.LocalFreeEnergySlope

/-!
# Sharp canonical upper bound from approximate-density Fock trials

First take the thermodynamic limit at each trial density. Interpolation
between the resulting bulk densities corrects the trial number errors.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- Physical finite-energy Fock trials in arbitrarily large boxes, with a
prescribed density tolerance and specific free-energy bound. -/
def HasFockDensityUpperBound (v : Interaction) (T : Temperature) (d δ A : ℝ) : Prop :=
  ∀ R : ℝ, ∃ (L : SideLength) (s : FockSpectralTrial L v),
    R ≤ L.val ∧ Summable s.weightedSectorEnergy ∧
      |s.meanParticles / L.val ^ 3 - d| ≤ δ ∧ s.freeEnergy T / L.val ^ 3 ≤ A

/-- Thermodynamic subsequence extraction puts an approximate-density trial
upper bound at an actual density within the same tolerance. -/
theorem HasFockDensityUpperBound.exists_bulk_bound {v : Interaction} {T : Temperature}
    {r D d δ A : ℝ} (hTrial : HasFockDensityUpperBound v T d δ A)
    (hr : confinementRange v < r) (hPacking : 54 * r ^ 3 * D ≤ 1)
    (hInterior : Icc (d - δ) (d + δ) ⊆ Ioo 0 D) :
    ∃ x ∈ Icc (d - δ) (d + δ), canonicalBulkFreeEnergy v T x ≤ A := by
  choose L s hL hE hMean hF using fun n : ℕ ↦ hTrial n
  let m (n : ℕ) := (s n).meanParticles / (L n).val ^ 3
  have hm (n : ℕ) : m n ∈ Icc (d - δ) (d + δ) := by
    change d - δ ≤ m n ∧ m n ≤ d + δ
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hMean n)
    constructor <;> dsimp only [m] <;> linarith only [h₁, h₂]
  obtain ⟨x, hx, φ, hφ, hLim⟩ := isCompact_Icc.tendsto_subseq (fun n ↦ hm n)
  have hBig : Tendsto (fun n ↦ (L (φ n)).val) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ hL (φ n)) (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  refine ⟨x, hx, canonicalBulkFreeEnergy_le_of_frequently_fockSpectralTrial
    (L ∘ φ) v T (fun n ↦ s (φ n)) hr hPacking (hInterior hx) hBig hLim ?_ ?_⟩
  · exact Eventually.of_forall fun n ↦ hE (φ n)
  · exact (Eventually.of_forall fun n ↦ hF (φ n)).frequently

/-- Values of a convex function between two densities are bounded by a
common upper bound at the two densities. -/
private theorem le_of_convexOn_of_le_endpoints {f : ℝ → ℝ} {S : Set ℝ} {x y d A : ℝ}
    (hf : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hxd : x < d) (hdy : d < y)
    (hX : f x ≤ A) (hY : f y ≤ A) : f d ≤ A := by
  let p := (y - d) / (y - x)
  let q := (d - x) / (y - x)
  have hYX : 0 < y - x := sub_pos.mpr (hxd.trans hdy)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hdy.le) hYX.le
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hxd.le) hYX.le
  have hSum : p + q = 1 := by dsimp only [p, q]; field_simp [hYX.ne']; ring
  have hMean : p * x + q * y = d := by dsimp only [p, q]; field_simp [hYX.ne']; ring
  calc
    f d ≤ p * f x + q * f y := by
      rw [← hMean]
      exact hf.2 hx hy hp hq hSum
    _ ≤ p * A + q * A := add_le_add (mul_le_mul_of_nonneg_left hX hp)
      (mul_le_mul_of_nonneg_left hY hq)
    _ = A := by rw [← add_mul, hSum, one_mul]

/-- Trial estimates at fixed offsets from a moving nominal density. Both
the density tolerance and the first-order free-energy error may be chosen
arbitrarily small before taking the dilute limit. -/
def HasLocalFockDensityUpperBounds {ι : Type*} (l : Filter ι)
    (v : ι → Interaction) (T : ι → Temperature) (u b P d : ι → ℝ) (η : ℝ) : Prop :=
  ∀ t ∈ Ioo (-η) η, ∀ δ > 0, ∀ ε > 0, ∀ᶠ i in l,
    HasFockDensityUpperBound (v i) (T i) (d i + t) δ
      (-P i + u i * (localScatteringPolynomial (b i) (d i + t) + ε))

/-- The same trials apply at a fixed shifted center in a smaller window. -/
theorem HasLocalFockDensityUpperBounds.translate {ι : Type*} {l : Filter ι}
    {v : ι → Interaction} {T : ι → Temperature} {u b P d : ι → ℝ} {η η' z : ℝ}
    (hTrial : HasLocalFockDensityUpperBounds l v T u b P d η) (hz : η' + |z| ≤ η) :
    HasLocalFockDensityUpperBounds l v T u b P (fun i ↦ d i + z) η' := by
  intro t ht δ hδ ε hε
  have ht' : z + t ∈ Ioo (-η) η :=
    ⟨by linarith only [ht.1, neg_abs_le z, hz], by linarith only [ht.2, le_abs_self z, hz]⟩
  simpa only [add_assoc] using hTrial (z + t) ht' δ hδ ε hε

private theorem tendsto_localScatteringPolynomial {ι : Type*} {l : Filter ι}
    {b d : ι → ℝ} {b₀ d₀ : ℝ} (hb : Tendsto b l (𝓝 b₀)) (hd : Tendsto d l (𝓝 d₀)) :
    Tendsto (fun i ↦ localScatteringPolynomial (b i) (d i)) l
      (𝓝 (localScatteringPolynomial b₀ d₀)) := by
  exact ((tendsto_const_nhds (x := (2 : ℝ))).mul (hd.pow 2)).sub ((hd.sub hb).pow 2)

set_option maxHeartbeats 600000 in
/-- The interpolation upper bound at the prescribed density, with arbitrary
first-order error. No relation between the density error and the dilute
scale is required. -/
theorem eventually_scaled_canonicalBulkFreeEnergy_le_of_fockDensityUpperBounds
    {ι : Type*} {l : Filter ι} {v : ι → Interaction} {T : ι → Temperature}
    {u b P d : ι → ℝ} {b₀ d₀ D η : ℝ}
    (hη : 0 < η) (hd₀ : d₀ ∈ Ioo 0 D) (hu : ∀ᶠ i in l, 0 < u i)
    (hb : Tendsto b l (𝓝 b₀)) (hd : Tendsto d l (𝓝 d₀))
    (hPacking : ∀ᶠ i in l, ∃ r : ℝ, confinementRange (v i) < r ∧ 54 * r ^ 3 * D ≤ 1)
    (hTrial : HasLocalFockDensityUpperBounds l v T u b P d η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (canonicalBulkFreeEnergy (v i) (T i) (d i) + P i) / u i ≤
      localScatteringPolynomial (b i) (d i) + ε := by
  let ρ := min d₀ (D - d₀)
  have hρ : 0 < ρ := lt_min hd₀.1 (sub_pos.mpr hd₀.2)
  have hρ₁ : ρ ≤ d₀ := min_le_left _ _
  have hρ₂ : ρ ≤ D - d₀ := min_le_right _ _
  have hCont : Continuous (fun t : ℝ ↦ localScatteringPolynomial b₀ (d₀ + t)) := by
    unfold localScatteringPolynomial
    fun_prop
  obtain ⟨a, ha, hNear⟩ := Metric.continuousAt_iff.mp (hCont.continuousAt (x := 0))
    (ε / 4) (by positivity)
  let t := min (η / 2) (min (a / 2) (ρ / 4))
  have ht : 0 < t := lt_min (half_pos hη) (lt_min (half_pos ha) (by positivity))
  have htη : t < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hta : t < a := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ha)
  have htρ : t ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hLeft : -t ∈ Ioo (-η) η := ⟨by linarith only [htη], by linarith only [ht, hη]⟩
  have hRight : t ∈ Ioo (-η) η := ⟨by linarith only [ht, hη], htη⟩
  have hPoly (z : ℝ) (hz : |z| < a) :
      ∀ᶠ i in l, localScatteringPolynomial (b i) (d i + z) <
        localScatteringPolynomial (b i) (d i) + ε / 2 := by
    have hLim := (tendsto_localScatteringPolynomial hb (hd.add (tendsto_const_nhds (x := z)))).sub
      (tendsto_localScatteringPolynomial hb hd)
    have hClose := hNear (show dist z 0 < a by simpa only [Real.dist_eq, sub_zero] using hz)
    rw [Real.dist_eq, add_zero] at hClose
    have hLimLT : localScatteringPolynomial b₀ (d₀ + z) - localScatteringPolynomial b₀ d₀ < ε / 2 :=
      ((abs_lt.mp hClose).2).trans (by linarith only [hε])
    exact ((tendsto_order.1 hLim).2 _ hLimLT).mono fun i hi ↦ by linarith only [hi]
  have hCentered := Metric.tendsto_nhds.1 hd (ρ / 4) (by positivity)
  filter_upwards [hu, hPacking, hCentered, hPoly (-t) (by rwa [abs_neg, abs_of_pos ht]),
    hPoly t (by rwa [abs_of_pos ht]), hTrial (-t) hLeft (t / 2) (half_pos ht) (ε / 2) (half_pos hε),
    hTrial t hRight (t / 2) (half_pos ht) (ε / 2) (half_pos hε)]
    with i hi hPack hCenter hPl hPr hTl hTr
  obtain ⟨r, hr, hPacking⟩ := hPack
  rw [Real.dist_eq, abs_lt] at hCenter
  have hInterior (z : ℝ) (hz : -t ≤ z ∧ z ≤ t) :
      Icc (d i + z - t / 2) (d i + z + t / 2) ⊆ Ioo 0 D := by
    intro x hx
    exact ⟨by linarith only [hx.1, hz.1, hCenter.1, hρ₁, htρ, hρ],
      by linarith only [hx.2, hz.2, hCenter.2, hρ₂, htρ, hρ]⟩
  have ht' : -t ≤ t := by linarith only [ht]
  have hInL := hInterior (-t) ⟨le_rfl, ht'⟩
  have hInR := hInterior t ⟨ht', le_rfl⟩
  obtain ⟨x, hx, hFx⟩ := hTl.exists_bulk_bound hr hPacking hInL
  obtain ⟨y, hy, hFy⟩ := hTr.exists_bulk_bound hr hPacking hInR
  have hCompare (z : ℝ)
      (hz : localScatteringPolynomial (b i) (d i + z) < localScatteringPolynomial (b i) (d i) + ε / 2) :
      -P i + u i * (localScatteringPolynomial (b i) (d i + z) + ε / 2) ≤
        -P i + u i * (localScatteringPolynomial (b i) (d i) + ε) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hz]) hi.le)
  have hUpper := le_of_convexOn_of_le_endpoints (convexOn_canonicalBulkFreeEnergy _ _ hr hPacking)
    (hInL hx) (hInR hy)
    (show x < d i by linarith only [hx.2, ht]) (show d i < y by linarith only [hy.1, ht])
    (hFx.trans (hCompare (-t) hPl)) (hFy.trans (hCompare t hPr))
  apply (div_le_iff₀ hi).2
  linarith only [hUpper]

/-- Every strict upper bound on the limiting scattering polynomial
eventually bounds the normalized canonical free energy. -/
theorem eventually_scaled_canonicalBulkFreeEnergy_lt_of_fockDensityUpperBounds
    {ι : Type*} {l : Filter ι} {v : ι → Interaction} {T : ι → Temperature}
    {u b P d : ι → ℝ} {b₀ d₀ D η : ℝ}
    (hη : 0 < η) (hd₀ : d₀ ∈ Ioo 0 D) (hu : ∀ᶠ i in l, 0 < u i)
    (hb : Tendsto b l (𝓝 b₀)) (hd : Tendsto d l (𝓝 d₀))
    (hPacking : ∀ᶠ i in l, ∃ r : ℝ, confinementRange (v i) < r ∧ 54 * r ^ 3 * D ≤ 1)
    (hTrial : HasLocalFockDensityUpperBounds l v T u b P d η)
    {A : ℝ} (hA : localScatteringPolynomial b₀ d₀ < A) :
    ∀ᶠ i in l, (canonicalBulkFreeEnergy (v i) (T i) (d i) + P i) / u i < A := by
  let ε := (A - localScatteringPolynomial b₀ d₀) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hA)
  have hPoly := (tendsto_order.1 (tendsto_localScatteringPolynomial hb hd)).2
    (A - ε) (by dsimp only [ε]; linarith only [hA])
  filter_upwards [hPoly, eventually_scaled_canonicalBulkFreeEnergy_le_of_fockDensityUpperBounds
    hη hd₀ hu hb hd hPacking hTrial hε] with i h₁ h₂
  linarith only [h₁, h₂]

/-- The sharp upper estimate throughout the interior of the trial window. -/
theorem eventually_scaled_canonicalBulkFreeEnergy_lt_at_offset_of_fockDensityUpperBounds
    {ι : Type*} {l : Filter ι} {v : ι → Interaction} {T : ι → Temperature}
    {u b P d : ι → ℝ} {b₀ d₀ D η t : ℝ}
    (ht : t ∈ Ioo (-η) η) (hd₀ : d₀ + t ∈ Ioo 0 D) (hu : ∀ᶠ i in l, 0 < u i)
    (hb : Tendsto b l (𝓝 b₀)) (hd : Tendsto d l (𝓝 d₀))
    (hPacking : ∀ᶠ i in l, ∃ r : ℝ, confinementRange (v i) < r ∧ 54 * r ^ 3 * D ≤ 1)
    (hTrial : HasLocalFockDensityUpperBounds l v T u b P d η)
    {A : ℝ} (hA : localScatteringPolynomial b₀ (d₀ + t) < A) :
    ∀ᶠ i in l, (canonicalBulkFreeEnergy (v i) (T i) (d i + t) + P i) / u i < A :=
  eventually_scaled_canonicalBulkFreeEnergy_lt_of_fockDensityUpperBounds
    (sub_pos.mpr (abs_lt.mpr ht)) hd₀ hu hb (hd.add tendsto_const_nhds) hPacking
    (hTrial.translate (show η - |t| + |t| ≤ η by linarith)) hA

end
end BoseEinstein
