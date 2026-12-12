import BoseEinstein.DeletionTransportTorusRoutePair
import BoseEinstein.DeletionTransportTorusSectionMean
import BoseEinstein.DeletionTransportSampledLabelOverlap
import BoseEinstein.GoodSiteRouteAcceptedMixture

/-! # The second moment of the physical accepted-route deletion mixture -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory
open scoped ENNReal

noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- A label assignment fixes the distinguished mark and assigns all
visited sites labels whose incoming anchors lie in those sites. -/
def deletionValidSiteLabels {J : Type*} (P : Finset J) (initialSite : J)
    (initial : I) (home : I → J) (a : J → I) : Prop :=
  a initialSite = initial ∧ ∀ j ∈ P, home (a j) = j

/-- The complete hard graph with the exclusions of the frozen positions. -/
def deletionFrozenTorusWeight (L : SideLength) (s : ℝ) (fixed : Finset K) (center : K → Torus L)
    (f : I → Torus L → ℝ) : (I → Torus L) → ℝ :=
  deletionCompleteGibbsWeight (fun x z : Torus L ↦ torusDistance L x z ≤ s)
    (fun i ↦ (⋃ k ∈ fixed, deletionTorusExclusionBall L (center k) s)ᶜ.indicator (f i))

omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem deletionTorusAnchorNeighbors_emb_le {A : Type*} [Fintype A] (L : SideLength)
    (anchor : I → Torus L) (e : A ↪ I) (r : ℝ) (a : A) :
    (deletionTorusAnchorNeighbors L (anchor ∘ e) r a).card ≤
      (deletionTorusAnchorNeighbors L anchor r (e a)).card := by
  classical
  apply Finset.card_le_card_of_injOn e
  · intro j hj
    exact (mem_deletionTorusAnchorNeighbors L anchor r (e a) (e j)).mpr
      ((mem_deletionTorusAnchorNeighbors L (anchor ∘ e) r a j).mp hj)
  · intro a _ b _ h
    exact e.injective h

private def deletionSiteLabelEmbedding {J : Type*} (P : Finset J)
    (a : J → I) (home : I → J) (ha : ∀ j ∈ P, home (a j) = j) : P ↪ I where
  toFun j := a j
  inj' j k h := Subtype.ext ((ha j j.property).symm.trans ((congrArg home h).trans (ha k k.property)))

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem deletionSiteLabelEmbedding_range {J : Type*} (P : Finset J)
    (a : J → I) (home : I → J) (ha : ∀ j ∈ P, home (a j) = j) :
    Finset.univ.map (deletionSiteLabelEmbedding P a home ha) = P.image a := by
  ext i
  constructor
  · rintro hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_image.mpr ⟨j, j.property, rfl⟩
  · rintro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩

private theorem deletionSiteEmbedding_range {J : Type*} [DecidableEq J] (P : Finset J) :
    Finset.univ.map (⟨Subtype.val, Subtype.val_injective⟩ : P ↪ J) = P := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.property, fun hi ↦ ⟨⟨i, hi⟩, rfl⟩⟩

/-- Sample a path using the accepted refinement law and then sample its
site labels independently. At the fixed distinguished site the draw is
the distinguished mark itself. The centered likelihood of the resulting
route-resampling mixture obeys the explicit depth-independent bound. -/
theorem deletionAcceptedTorusMixture_secondMoment_le
    {b depth j : ℕ} {Good : (i : ℕ) → Child (b ^ i) → Prop}
    {O : (i : ℕ) → Child (b ^ i) → Option (Obstacle b)} {x y : ℕ → Child b}
    (hb : 4 ≤ b) (hj : j < depth) (hb30 : 30 < b) (hAccept : Accepted depth Good O x y)
    (hChild : ∀ i < depth, ∀ (v : Child (b ^ i)) (u : Child b), Good i v → Safe (O i v) u →
      Good (i + 1) (nextPoint b i (v, u)))
    (hContract : Real.exp 1 * (12279600 / (b : ℝ)) < 1)
    (L : SideLength) (s : ℝ) (hs₀ : 0 ≤ s) (hs : s ≤ torusMeshWidth L (b ^ (j + 1)))
    (initialSite : Child (b ^ (j + 1))) (initial : I)
    (home : I → Child (b ^ (j + 1))) (anchor : I → Torus L)
    (hCell : ∀ i, anchor i ∈ torusMeshCell L (home i))
    (fixed : Finset K) (center : K → Torus L)
    (f : I → Torus L → ℝ) {M ε G q : ℝ} {d dExt : ℕ}
    (hM : 0 ≤ M) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2) (hG : 1 ≤ G) (hq : 0 ≤ q) :
    let J := Child (b ^ (j + 1))
    let P := GoodRoutePath Good x y (j + 1)
    let sites := fun p : P ↦ p.val.val.support.toFinset
    let r := torusMeshWidth L (b ^ (j + 1))
    let vol := 4 * Real.pi * s ^ 3
    let c := 1 - M * ((dExt : ℝ) * vol)
    let κ := 14 * ε + q * (G / c - 1)
    let μ := (volume : Measure (Torus L))
    let μI := Measure.pi (fun _ : I ↦ μ)
    let W := deletionFrozenTorusWeight L s fixed center f
    let base := μI.withDensity (fun w ↦ ENNReal.ofReal (deletionNormalizedDensity μI W w))
    let valid := fun (p : P) (a : J → I) ↦ deletionValidSiteLabels (sites p) initialSite initial home a
    ∀ (draw : P → J → PMF I) (tilt : P → (J → I) → I → Torus L → ℝ),
    (∀ p, initialSite ∈ sites p) →
    (∀ p, draw p initialSite = PMF.pure initial) →
    (∀ p t, t ∈ sites p → ∀ a ∈ (draw p t).support, home a = t) →
    (∀ p t, t ∈ (sites p).erase initialSite → ∀ a, (draw p t).toMeasure.real {a} ≤ q) →
    DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ f i) →
    (∀ i u, f i u ≠ 0 → torusDistance L (anchor i) u ≤ 6 * r) →
    (∀ p a, valid p a → DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ tilt p a i)) →
    (∀ p a, valid p a → ∀ i ∉ (sites p).image a, tilt p a i = f i) →
    (∀ p a, valid p a → tilt p a initial = f initial) →
    (∀ p a, valid p a → ∀ i u, tilt p a i u ≤ G * f i u) →
    (∀ i, (deletionTorusAnchorNeighbors L anchor (50 * r) i).card ≤ d) →
    (∀ S : Finset I, ∀ᵐ z ∂deletionExteriorMeasure
        (Measure.pi (fun _ : {i // i ∉ S} ↦ μ)) (Measure.pi (fun _ : S ↦ μ))
        (W ∘ (splitConfinedGroups (fun _ : I ↦ Torus L) S).symm),
      ∀ i : S, (deletionRouteLocalCenters L r S fixed center z (anchor i)).card ≤ dExt) →
    IsProbabilityMeasure base → 0 < c →
    0 < 1 - (M / c) * (((2 * d : ℕ) : ℝ) * vol) →
    (M / c) * vol / (1 - (M / c) * (((2 * d : ℕ) : ℝ) * vol)) ≤ ε →
    κ * (379 * (b : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (b : ℝ)))⁻¹ →
    let R := fun p a ↦ by
      classical
      exact if valid p a then
        deletionSectionLikelihood (fun _ : I ↦ μ) ((sites p).image a) W
          (deletionFrozenTorusWeight L s fixed center (tilt p a))
        else fun _ ↦ 1
    let Rmix := fun p ↦ deletionSampledLabelLikelihood (fun t ↦ (draw p t).toMeasure) (R p)
    let Raccept := averagedDeletionLikelihood Finset.univ (acceptedRouteMass hb hAccept hChild (j + 1)) Rmix
    Integrable Raccept base ∧ Integrable (fun u ↦ (Raccept u - 1) ^ 2) base ∧
      (∫ u, (Raccept u - 1) ^ 2 ∂base) ≤
        Real.exp ((54 * (10233 * (b : ℝ)) / (1 - Real.exp 1 * (12279600 / (b : ℝ))) + 1) *
          (κ * (379 * (b : ℝ) * 61 ^ 3))) - 1 := by
  classical
  intro J P sites r vol c κ μ μI W base valid draw tilt hSite hInitial hHome hAtom hf hSupport
    hTilt hOutside hShared hDom hCap hExt hProb hc hSmall hLoss hκSmall R Rmix Raccept
  let siteLaw (p : P) (t : J) := (draw p t).toMeasure
  have hRadius : 0 < b ^ (j + 1) := pow_pos (by omega) _
  have hc₁ : c ≤ 1 := sub_le_self _ (mul_nonneg hM
    (mul_nonneg (Nat.cast_nonneg _) (by dsimp [vol]; positivity)))
  have hGc : 1 ≤ G / c := (le_div_iff₀ hc).2 (by simpa only [one_mul] using hc₁.trans hG)
  have hκ₀ : 0 ≤ κ := add_nonneg (mul_nonneg (by norm_num) hε₀) (mul_nonneg hq (sub_nonneg.mpr hGc))
  have hMean (p : P) (a : J → I) : Integrable (R p a) base ∧ (∫ u, R p a u ∂base) = 1 := by
    by_cases ha : valid p a
    · have h := deletionSectionLikelihood_torus_integrable_mean_one L ((sites p).image a)
        anchor r s hs₀ hs fixed center f (tilt p a) (hOutside p a ha) hSupport hM (by linarith)
        hf (hTilt p a ha) (hDom p a ha)
        (fun i ↦ (deletionTorusAnchorNeighbors_emb_le L anchor
          (⟨Subtype.val, Subtype.val_injective⟩ : ↥((sites p).image a) ↪ I) (50 * r) i).trans (hCap i))
        hc hSmall hLoss hProb (hExt ((sites p).image a))
      simpa only [R, ite_eq_left ha, base, μI, μ, W, deletionFrozenTorusWeight] using h
    · simp [R, ha]
  have hPairValid (p p' : P) (a a' : J → I) (ha : valid p a) (ha' : valid p' a') :
      Integrable (fun u ↦ R p a u * R p' a' u) base ∧
        (∫ u, R p a u * R p' a' u ∂base) ≤ Real.exp (14 * ε * routePairEncounters 30 (p, p')) *
          (G / c) ^ (((sites p).image a ∩ (sites p').image a').erase initial).card := by
    let e (p : P) : sites p ↪ J := ⟨Subtype.val, Subtype.val_injective⟩
    let names := deletionSiteLabelEmbedding (sites p) a home ha.2
    let names' := deletionSiteLabelEmbedding (sites p') a' home ha'.2
    have hNames : Finset.univ.map names = (sites p).image a :=
      deletionSiteLabelEmbedding_range (sites p) a home ha.2
    have hNames' : Finset.univ.map names' = (sites p').image a' :=
      deletionSiteLabelEmbedding_range (sites p') a' home ha'.2
    let labels := (deletionLabelBlockEquiv (Finset.univ.map names) (Finset.univ.map names')).toEmbedding.trans
      (⟨Subtype.val, Subtype.val_injective⟩ : ↥(Finset.univ.map names ∪ Finset.univ.map names') ↪ I)
    have hCount := deletionSectionLikelihood_pair_torusRoutes_le L hRadius (e p) (e p') names names'
      initial home anchor (fun t ↦ ha.2 t t.property) (fun t ↦ ha'.2 t t.property) hCell
      fixed center s hs₀ hs f (tilt p a) (tilt p' a') hM hε₁ hG hf (hTilt p a ha) (hTilt p' a' ha')
      hSupport (hNames ▸ hOutside p a ha) (hNames' ▸ hOutside p' a' ha') (hShared p a ha)
      (hDom p a ha) (hDom p' a' ha') hProb hc hSmall hLoss
      (fun i ↦ (deletionTorusAnchorNeighbors_emb_le L anchor labels (50 * r) i).trans (hCap (labels i)))
      (hExt (Finset.univ.map names ∪ Finset.univ.map names'))
    dsimp only at hCount
    rw [hNames, hNames', deletionSiteEmbedding_range (sites p), deletionSiteEmbedding_range (sites p')] at hCount
    simpa only [R, ite_eq_left ha, ite_eq_left ha', routePairEncounters, sites,
      base, μI, μ, c, vol, W, deletionFrozenTorusWeight] using hCount
  have hPair (p p' : P) (a a' : J → I) : Integrable (fun u ↦ R p a u * R p' a' u) base := by
    by_cases ha : valid p a
    · by_cases ha' : valid p' a'
      · exact (hPairValid p p' a a' ha ha').1
      · simpa only [R, ite_eq_left ha, ite_eq_right ha', mul_one] using (hMean p a).1
    · simpa only [R, ite_eq_right ha, one_mul] using (hMean p' a').1
  have hRmix (p : P) : Integrable (Rmix p) base := integrable_deletionSampledLabelLikelihood
    (siteLaw p) (R p) (fun a ↦ (hMean p a).1)
  have hMixPair (p p' : P) : Integrable (fun u ↦ Rmix p u * Rmix p' u) base :=
    integrable_deletionSampledLabelLikelihood_pair (siteLaw p) (siteLaw p') (R p) (R p') (hPair p p')
  have hMixL2 : MemLp Raccept 2 base := by
    dsimp only [Raccept, averagedDeletionLikelihood]
    apply memLp_finsetSum
    intro p _
    apply MemLp.const_mul
    apply (memLp_two_iff_integrable_sq (hRmix p).aestronglyMeasurable).mpr
    simpa only [pow_two] using hMixPair p p
  refine ⟨integrable_finsetSum _ (fun p _ ↦ (hRmix p).const_mul _),
    (memLp_two_iff_integrable_sq (hMixL2.sub (memLp_const _)).aestronglyMeasurable).mp
      (hMixL2.sub (memLp_const _)), ?_⟩
  apply acceptedRouteMixture_secondMoment_le hb hAccept hChild hj hb30 hContract hκ₀ hκSmall Rmix hRmix
    (fun p ↦ integral_deletionSampledLabelLikelihood (siteLaw p) (R p)
      (fun a ↦ (hMean p a).1) (fun a ↦ (hMean p a).2))
    hMixPair
  intro p p'
  have hCard : (((sites p) ∩ (sites p')).erase initialSite).card ≤ routePairEncounters 30 (p, p') :=
    Finset.card_erase_le.trans (deletionCommonLabels_card_le_routeEncounterCount (sites p) (sites p') id
      (sites p) (sites p') (deletionTorusNearSites 30) (fun _ hi ↦ hi) (fun _ hi ↦ hi)
      (fun _ _ _ _ h ↦ h) fun t ↦ (mem_deletionTorusNearSites 30 t t).mpr (fun i ↦ Or.inl (by simp)))
  have hHomes := ae_deletionRouteChoices_home (siteLaw p) (siteLaw p') (sites p) (sites p') home
    (fun t ht ↦ ae_deletionSiteLabel_home (draw p t) home t (hHome p t ht))
    (fun t ht ↦ ae_deletionSiteLabel_home (draw p' t) home t (hHome p' t ht))
  apply integral_deletionSampledLabelLikelihood_pair_le (siteLaw p) (siteLaw p')
    (R p) (R p') (hPair p p') (sites p) (sites p') initialSite (hSite p) home
    (c := 14 * ε) hq hGc hCard
    (fun t ht ↦ hAtom p' t (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1,
      (Finset.mem_inter.mp (Finset.mem_erase.mp ht).2).2⟩)) hHomes
  have hEval := measurePreserving_eval (fun t ↦ (siteLaw p t).prod (siteLaw p' t)) initialSite
  have hL := ((measurePreserving_fst (μ := siteLaw p initialSite) (ν := siteLaw p' initialSite)).comp
    hEval).quasiMeasurePreserving
  have hR := ((measurePreserving_snd (μ := siteLaw p initialSite) (ν := siteLaw p' initialSite)).comp
    hEval).quasiMeasurePreserving
  have hFix (p : P) : ∀ᵐ a ∂siteLaw p initialSite, a = initial := by
    simp only [siteLaw, hInitial p, PMF.toMeasure_pure]
    exact (ae_dirac_iff (measurableSet_singleton initial)).mpr rfl
  filter_upwards [hHomes, hL.ae (hFix p), hR.ae (hFix p')] with z hz hz₁ hz₂
  change (z initialSite).1 = initial at hz₁
  change (z initialSite).2 = initial at hz₂
  have hValid : valid p (fun t ↦ (z t).1) := ⟨hz₁, hz.1⟩
  have hValid' : valid p' (fun t ↦ (z t).2) := ⟨hz₂, hz.2⟩
  simpa only [hz₁] using
    (hPairValid p p' (fun t ↦ (z t).1) (fun t ↦ (z t).2) hValid hValid').2

end
end BoseEinstein
