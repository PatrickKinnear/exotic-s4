import ExoticS4.Paper.Manifold.ProductBarThetaCutEuler
import ExoticS4.Lib.HomotopySphere.AugmentedSingular.FourManifold
import TauCeti.Geometry.Manifold.Instances.PunctureFilling
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

/-! # Filling the signed ends of the bar-45 theta cut (X l.1619–1624) -/

open Set Topology Metric Filter
open OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular
open scoped Manifold

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

private abbrev Disk := ↥(ball (0 : ℂ) 1)
private abbrev PuncturedDisk := ↥(ball (0 : ℂ) 1 \ {0})

/-- A connected closed surface has rational Euler characteristic at most two.
Restriction to one local homology stalk bounds the top Betti number even
without choosing an orientation (X l.1619–1624). -/
private theorem surface_euler_le_two {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace ℂ M] {e : ℤ}
    (he : HasEulerCharacteristic ℚ M e) : e ≤ 2 := by
  let A := chain ℚ M
  let P := LocalHomology.atlas_of_chartedSpace (X := M) 𝓘(ℝ, ℂ) Complex.finrank_real_complex
  let x := Classical.arbitrary M
  let r := LocalHomology.restrictionMap (k := ℚ) (subset_univ ({x} : Set M))
  have inj : Function.Injective (r.homologyMap 3) := by
    apply r.injective_iff.mpr
    intro z hz hb
    obtain ⟨w, rfl⟩ := (LocalHomology.awayFrom ℚ (univ : Set M)).exists_lift z
    exact LocalHomology.isBoundary_of_one_stalk P (x := x) hz (by decide) hb
  let L := (LocalHomology.Frame.hasLocalOrientationModule P (k := ℚ) x).rank_one.some
  let f := L.toLinearMap.comp ((r.homologyMap 3).comp
    ((LocalHomology.relativeToEmpty (k := ℚ) M).homologyMap 3))
  have hf : Function.Injective f := L.injective.comp (inj.comp
    (LocalHomology.bijective_relativeToEmpty (by decide : 1 < 3)).injective)
  have htop : Module.finrank ℚ (A.H 3) ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hsum := AugmentedComplex.HasEulerCharacteristic.unique
    (AugmentedComplex.HasEulerCharacteristic.of_vanishing_above (n := 3)
      (fun i hi => LocalHomology.vanishes_above_dimension P (by omega)) he.finite) he
  let := ChartedSpace.locallyPathConnectedSpace ℂ M
  let := PathConnectedSpace.of_locallyPathConnectedSpace (X := M)
  have hz (i : ℕ) (hv : A.Vanishes i) : Module.finrank ℚ (A.H i) = 0 :=
    have := AugmentedComplex.vanishes_iff.mp hv
    Module.finrank_zero_of_subsingleton
  change A.partialEulerSum 3 = 1 - e at hsum
  norm_num [AugmentedComplex.partialEulerSum, hz 0 Suspension.vanishes_augmentation_of_nonempty,
    hz 1 Paths.vanishes_reduced_zero, Finset.sum_range_succ] at hsum
  change (Module.finrank ℚ (A.H 2) : ℤ) + -↑(Module.finrank ℚ (A.H 3)) = 1 - e at hsum
  omega

open TauCeti.PunctureFilling

private theorem euler_filling {Y J : Type} [TopologicalSpace Y] [Fintype J]
    (φ : J → PuncturedDisk → Y) (hφ : ∀ j, IsOpenEmbedding (φ j))
    (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) {e : ℤ}
    (he : HasEulerCharacteristic ℚ Y e) :
    HasEulerCharacteristic ℚ (TauCeti.PunctureFilling φ) (e + Fintype.card J) := by
  let M := TauCeti.PunctureFilling φ
  let A := range (incl φ)
  let B (j : J) := range (disc φ j)
  have ho := isOpenEmbedding_incl (fun i => (hφ i).continuous)
  have hD (j : J) := isOpenEmbedding_disc (fun i => (hφ i).continuous) (hφ j)
  have hbd : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hij
    refine disjoint_left.mpr fun x hx hy => ?_
    induction x using TauCeti.PunctureFilling.induction <;>
      simp only [B, mem_range, disc_eq_incl_iff, disc_eq_center_iff] at hx hy
    · exact disjoint_left.mp (hd hij) ⟨_, hx.choose_spec.choose_spec.2⟩
        ⟨_, hy.choose_spec.choose_spec.2⟩
    · exact hij (hx.choose_spec.2.trans hy.choose_spec.2.symm)
  have hA := HasEulerCharacteristic.homeomorph ho.isEmbedding.toHomeomorph he
  have disk := HasEulerCharacteristic.homeomorph (Homeomorph.unitBall (E := ℂ))
    (HasEulerCharacteristic.contractible (k := ℚ) (X := ℂ))
  have hb := StandardMarking.euler_finite_union B (fun _ => 1) (fun j => (hD j).isOpen_range)
    hbd (fun j => HasEulerCharacteristic.homeomorph (hD j).isEmbedding.toHomeomorph disk)
  have cover : univ ⊆ interior A ∪ interior (⋃ j, B j) := by
    rw [ho.isOpen_range.interior_eq, (isOpen_iUnion fun j => (hD j).isOpen_range).interior_eq]
    exact fun z _ => TauCeti.PunctureFilling.induction (fun x => Or.inl (mem_range_self x))
      (fun j => Or.inr (mem_iUnion_of_mem j ⟨0, disc_zero j⟩)) z
  let u := Homeomorph.unitBall (E := ℂ)
  have u0 : u 0 = 0 := Subtype.ext Homeomorph.coe_unitBall_apply_zero
  let punct := u.subtype (p := fun z => z ≠ 0) (q := fun z => z ≠ 0)
    (fun z => by rw [← u0, u.injective.ne_iff])
  have hp := HasEulerCharacteristic.homeomorph punct (StandardMarking.euler_puncturedPlane 0)
  have hI (j : J) : HasEulerCharacteristic ℚ ↥(A ∩ B j) 0 := by
    let v := (hD j).isEmbedding.homeomorphOfSubsetRange (show A ∩ B j ⊆ range (disc φ j)
      from inter_subset_right)
    apply HasEulerCharacteristic.homeomorph v
    rw [preimage_inter, show disc φ j ⁻¹' A = {0}ᶜ from disc_preimage_range_incl j,
      show disc φ j ⁻¹' B j = univ from preimage_range _, inter_univ]
    exact hp
  have hi := StandardMarking.euler_finite_union (fun j => A ∩ B j) (fun _ => 0)
    (fun j => ho.isOpen_range.inter (hD j).isOpen_range)
    (fun _ _ h => (hbd h).mono inter_subset_right inter_subset_right) hI
  rw [← inter_iUnion] at hi
  simpa using HasEulerCharacteristic.open_cover cover hA hb hi

private def discPuncture (w : PuncturedDisk) : ({0}ᶜ : Set ℂ) := ⟨w.val, w.property.2⟩

private noncomputable def radialPoint (w : PuncturedDisk) : Circle × ℝ :=
  let q := homeomorphUnitSphereProd ℂ (discPuncture w)
  (q.1, q.2)

private theorem radialPoint_open : IsOpenEmbedding radialPoint := by
  have inc : IsOpenEmbedding discPuncture := IsOpenEmbedding.inclusion (sdiff_subset_compl _ _)
    ((isOpen_ball.sdiff isClosed_singleton).preimage continuous_subtypeVal)
  have val : IsOpenEmbedding ((↑) : Ioi (0 : ℝ) → ℝ) := isOpen_Ioi.isOpenEmbedding_subtypeVal
  exact (IsOpenEmbedding.id (X := Circle)).prodMap val |>.comp
    ((homeomorphUnitSphereProd ℂ).isOpenEmbedding.comp inc)

private theorem radialPoint_height (w : PuncturedDisk) : (radialPoint w).2 = ‖w.val‖ :=
  homeomorphUnitSphereProd_apply_snd_coe _ _

private theorem radialPoint_hits (z : Circle) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ w : PuncturedDisk, radialPoint w = (z, t) := by
  let q : Circle × Ioi (0 : ℝ) := (z, ⟨t, ht⟩)
  let v := (homeomorphUnitSphereProd ℂ).symm q
  have hv : (homeomorphUnitSphereProd ℂ) v = q := (homeomorphUnitSphereProd ℂ).apply_symm_apply q
  have htval : ‖v.val‖ = t := (homeomorphUnitSphereProd_apply_snd_coe ℂ v).symm.trans
    (congrArg (fun p : Circle × Ioi (0 : ℝ) => p.2.val) hv)
  let w : PuncturedDisk := ⟨v.val, mem_ball_zero_iff.mpr (htval ▸ ht'), v.property⟩
  exact ⟨w, congrArg (fun p : Circle × Ioi (0 : ℝ) => (p.1, p.2.val)) hv⟩

private def band (c : Circle × ℝ → RoundedBoundary) (a : ℝ) : Set RoundedBoundary :=
  c '' {q | |q.2| < a}

private def closedBand (c : Circle × ℝ → RoundedBoundary) (a : ℝ) : Set RoundedBoundary :=
  c '' (univ ×ˢ Icc (-a) a)

private noncomputable def flipLevel (b : Bool) : (Circle × ℝ) ≃ₜ (Circle × ℝ) :=
  if b then Homeomorph.refl _ else (Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)

private theorem flip_abs (b : Bool) (p : Circle × ℝ) : |(flipLevel b p).2| = |p.2| := by
  cases b <;> simp [flipLevel]

private def centers (c : Fin 3 → Circle × ℝ → RoundedBoundary) : Set RoundedBoundary :=
  ⋃ i, range fun z : Circle => c i (z, 0)

private theorem center_in_band (c : Circle × ℝ → RoundedBoundary) (z : Circle) :
    c (z, 0) ∈ band c 1 := ⟨(z, 0), by norm_num, rfl⟩

private theorem radial_mem (w : PuncturedDisk) : 0 < (radialPoint w).2 ∧ (radialPoint w).2 < 1 :=
  ⟨radialPoint_height w ▸ norm_pos_iff.mpr w.property.2,
    radialPoint_height w ▸ mem_ball_zero_iff.mp w.property.1⟩

private theorem half_mem_cut (c : Fin 3 → Circle × ℝ → RoundedBoundary)
    (hc : ∀ i, IsOpenEmbedding (c i)) (hd : Pairwise fun i j => Disjoint (band (c i) 1)
      (band (c j) 1)) (j : Bool × Fin 3) (w : PuncturedDisk) :
    c j.2 (flipLevel j.1 (radialPoint w)) ∈ (centers c)ᶜ := by
  have ht : |(flipLevel j.1 (radialPoint w)).2| = (radialPoint w).2 :=
    (flip_abs ..).trans (abs_of_pos (radial_mem w).1)
  intro h
  obtain ⟨i, z, hz⟩ := mem_iUnion.mp h
  by_cases hij : j.2 = i
  · subst i
    have ht0 := congrArg (fun p : Circle × ℝ => |p.2|) ((hc j.2).injective hz)
    exact (radial_mem w).1.ne (by simpa using ht0.trans ht)
  · exact disjoint_left.mp (hd hij) ⟨_, ht ▸ (radial_mem w).2, rfl⟩
      (hz ▸ center_in_band (c i) z)

section Fill

variable (c : Fin 3 → Circle × ℝ → RoundedBoundary)
  (hc : ∀ i, IsOpenEmbedding (c i)) (hd : Pairwise fun i j =>
    Disjoint (band (c i) 1) (band (c j) 1))

private noncomputable def half (j : Bool × Fin 3) (w : PuncturedDisk) : ↥(centers c)ᶜ :=
  ⟨_, half_mem_cut c hc hd j w⟩

private theorem half_open (j : Bool × Fin 3) : IsOpenEmbedding (half c hc hd j) :=
  let h := (hc j.2).comp ((flipLevel j.1).isOpenEmbedding.comp radialPoint_open)
  ⟨h.isEmbedding.codRestrict _ (half_mem_cut c hc hd j),
    (h.isOpenMap.codRestrict (half_mem_cut c hc hd j)).isOpen_range⟩

private theorem half_disjoint : Pairwise fun i j =>
    Disjoint (range (half c hc hd i)) (range (half c hc hd j)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  apply disjoint_left.mpr
  rintro x ⟨w, hw⟩ ⟨v, hv⟩
  have eq : c i (flipLevel a (radialPoint w)) = c j (flipLevel b (radialPoint v)) :=
    congrArg Subtype.val (hw.trans hv.symm)
  have mem (k s u) : c k (flipLevel s (radialPoint u)) ∈ band (c k) 1 :=
    ⟨_, ((flip_abs ..).trans (abs_of_pos (radial_mem u).1)).trans_lt (radial_mem u).2, rfl⟩
  by_cases hij : i = j
  · subst j
    have ht := congrArg Prod.snd ((hc i).injective eq)
    cases a <;> cases b <;> simp_all [flipLevel] <;> linarith [(radial_mem w).1, (radial_mem v).1]
  · exact disjoint_left.mp (hd hij) (mem i a w) (eq.symm ▸ mem j b v)

include hc in
private theorem narrow_band (i : Fin 3) (x : ↥(centers c)ᶜ) :
    ∃ a : ℝ, 0 < a ∧ x.val ∉ closedBand (c i) a := by
  by_cases h : x.val ∈ range (c i)
  · obtain ⟨q, hq⟩ := h
    have nz : q.2 ≠ 0 := fun hz => x.property (mem_iUnion_of_mem i ⟨q.1,
      (congrArg (c i) (Prod.ext rfl hz.symm : (q.1, 0) = q)).trans hq⟩)
    refine ⟨|q.2| / 2, half_pos (abs_pos.mpr nz), fun ⟨p, hp, he⟩ => ?_⟩
    obtain rfl := (hc i).injective (he.trans hq.symm)
    exact (not_le.mpr (half_lt_self (abs_pos.mpr nz))) (abs_le.mpr hp.2)
  · exact ⟨1, one_pos, fun hx => h (image_subset_range _ _ hx)⟩

private theorem fill_t2 : T2Space (TauCeti.PunctureFilling (half c hc hd)) := by
  apply TauCeti.PunctureFilling.t2Space (fun j => (half_open c hc hd j).continuous)
    (fun j => (half_open c hc hd j).isOpenMap)
  · intro j x
    obtain ⟨a, ha, hxa⟩ := narrow_band c hc j.2 x
    let K := closedBand (c j.2) a
    have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image (hc j.2).continuous).isClosed
    let f : ↥(centers c)ᶜ → RoundedBoundary := Subtype.val
    apply disjoint_of_disjoint_of_mem (disjoint_compl_left (a := f ⁻¹' K))
      ((hK.preimage continuous_subtypeVal).isOpen_compl.mem_nhds hxa)
    apply mem_map.mpr
    refine ⟨ball (0 : ℂ) a, ball_mem_nhds _ ha, ?_⟩
    intro w hw
    exact ⟨_, ⟨trivial, abs_le.mp (((flip_abs ..).trans (abs_of_pos (radial_mem w).1)).le.trans
      ((radialPoint_height w).le.trans (mem_ball_zero_iff.mp hw).le))⟩, rfl⟩
  · exact fun i j h => disjoint_of_disjoint_of_mem (half_disjoint c hc hd h)
      range_mem_map range_mem_map

private theorem band_covered (x : ↥(centers c)ᶜ) (i : Fin 3) {a : ℝ} (ha : a ≤ 1) :
    x.val ∈ band (c i) a ↔ ∃ b : Bool, x ∈ half c hc hd (b,i) '' {w | ‖w.val‖ < a} := by
  constructor
  · rintro ⟨⟨z,t⟩, (ht : |t| < a), he⟩
    have hn : t ≠ 0 := fun h => x.property (mem_iUnion_of_mem i ⟨z, h ▸ he⟩)
    obtain ⟨w, hw⟩ := radialPoint_hits z (abs_pos.mpr hn) (ht.trans_le ha)
    have hnorm : ‖w.val‖ = |t| := (radialPoint_height w).symm.trans (congrArg Prod.snd hw)
    refine ⟨decide (0 < t), w, hnorm.trans_lt ht, Subtype.ext ?_⟩
    change c i (flipLevel _ (radialPoint w)) = x.val
    rw [hw, ← he]
    rcases lt_or_gt_of_ne hn with h | h <;> simp [h, flipLevel, abs_of_neg, abs_of_pos, h.not_gt]
  · rintro ⟨b, w, hw, rfl⟩
    exact ⟨_, ((flip_abs ..).trans ((abs_of_pos (radial_mem w).1).trans (radialPoint_height w))).trans_lt hw, rfl⟩

private theorem fill_compact : CompactSpace (TauCeti.PunctureFilling (half c hc hd)) := by
  let φ := half c hc hd
  let U := ⋃ i, band (c i) (1/2)
  let := roundedGenusTwoMarking.compact
  have hU : IsOpen U := isOpen_iUnion fun i =>
    (hc i).isOpenMap _ (isOpen_lt continuous_snd.abs continuous_const)
  have hcore : Uᶜ ⊆ range ((↑) : ↥(centers c)ᶜ → RoundedBoundary) := by
    rw [Subtype.range_coe]
    exact compl_subset_compl.mpr (iUnion_mono fun i _ ⟨z, hz⟩ =>
      ⟨(z, 0), by norm_num, hz⟩)
  apply TauCeti.PunctureFilling.compactSpace (r := 1/2) (by norm_num)
  have eq : (⋃ j, φ j '' {w | ‖w.val‖ < 1/2}) = Subtype.val ⁻¹' U := by
    ext x
    simp only [U, mem_preimage, mem_iUnion, Prod.exists,
      band_covered c hc hd x _ (by norm_num : (1/2 : ℝ) ≤ 1)]
    exact exists_comm
  exact eq.symm ▸ IsInducing.subtypeVal.isCompact_preimage' hU.isClosed_compl.isCompact hcore

include hc hd in
private theorem cut_not_connected (he : HasEulerCharacteristic ℚ ↥(centers c)ᶜ (-2)) :
    ¬ IsConnected (centers c)ᶜ := by
  intro h
  let φ := half c hc hd
  let M := TauCeti.PunctureFilling φ
  let := isConnected_iff_connectedSpace.mp h
  let _ : ConnectedSpace M := TauCeti.PunctureFilling.connectedSpace
  let _ : CompactSpace M := fill_compact c hc hd
  let _ : T2Space M := fill_t2 c hc hd
  have hclosed : IsClosed (centers c) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((hc i).continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  let O : TopologicalSpace.Opens RoundedBoundary := ⟨_, hclosed.isOpen_compl⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥(centers c)ᶜ :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) O)
  let _ : ChartedSpace ℂ ↥(centers c)ᶜ := ChartedSpace.ofFinrankEq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 2)) _ (by simp)
  let _ : ChartedSpace ℂ M := TauCeti.PunctureFilling.chartedSpace (half_open c hc hd)
  have hχ : HasEulerCharacteristic ℚ M 4 := by
    simpa [M, φ, Fintype.card_prod] using
      euler_filling φ (half_open c hc hd) (half_disjoint c hc hd) he
  have bound := surface_euler_le_two hχ
  omega

end Fill

/-- The two specified outer levels belong to different components of the
physical three-cuff complement (X l.1619–1624). -/
theorem thetaCut_distinct_components {d : C(Circle, RoundedBoundary)} (c : Collar)
    (hc : c.source = univ) (h0 : ∀ z : Circle, c (z, 0) = d z)
    {δ : Bool → ℝ} (hδ : ∀ b, 0 < δ b)
    (hdis : ∀ b, Disjoint c.target (closedSelfCollar b (δ b))) :
    let Y := (range (selfCuff true) ∪ range (selfCuff false) ∪ range d)ᶜ
    connectedComponentIn Y (c (1, 1)) ≠ connectedComponentIn Y (c (1, -1)) := by
  intro Y
  let scale b := (Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft₀ (δ b) (hδ b).ne')
  let sc (b : Bool) := (selfCuffCollar b) ∘ scale b
  let C : Fin 3 → Circle × ℝ → RoundedBoundary := ![sc true, sc false, c]
  have hs (b : Bool) : IsOpenEmbedding (sc b) :=
    ((selfCuffCollar b).toOpenPartialHomeomorph.isOpenEmbedding (selfCuffCollar_source b)).comp
      (scale b).isOpenEmbedding
  have hC (i) : IsOpenEmbedding (C i) := by
    fin_cases i <;> first | exact hs _ | exact c.toOpenPartialHomeomorph.isOpenEmbedding hc
  have hband (b) : band (sc b) 1 ⊆ closedSelfCollar b (δ b) := by
    rintro _ ⟨q, (h : |q.2| < 1), rfl⟩
    exact ⟨scale b q, ⟨trivial, abs_le.mp (by
      simpa [scale, abs_mul, abs_of_pos (hδ b)] using mul_le_mul_of_nonneg_left h.le (hδ b).le)⟩, rfl⟩
  have strip (b) : closedSelfCollar b (δ b) ⊆ (selfStrip b : Set _) :=
    fun _ ⟨q, _, h⟩ => h ▸ selfCuffCollar_target b ▸ (selfCuffCollar b).map_source (by simp)
  have extBand : band c 1 ⊆ c.target :=
    fun _ ⟨q, _, h⟩ => h ▸ c.map_source (hc ▸ mem_univ q)
  have hd : Pairwise fun i j => Disjoint (band (C i) 1) (band (C j) 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact selfStrips_disjoint.mono ((hband _).trans (strip _)) ((hband _).trans (strip _))
      | exact selfStrips_disjoint.symm.mono ((hband _).trans (strip _)) ((hband _).trans (strip _))
      | exact (hdis _).mono extBand (hband _)
      | exact (hdis _).symm.mono (hband _) extBand
  have sc0 (b z) : sc b (z,0) = selfCuff b z := by simp [sc, scale, selfCuffCollar_zero]
  have eqY : (centers C)ᶜ = Y := by
    ext x
    simp [centers, Y, C, Fin.forall_fin_succ, sc0, h0, and_assoc]
  have inSelf (b z) : selfCuff b z ∈ closedSelfCollar b (δ b) :=
    ⟨(z, 0), ⟨trivial, neg_nonpos.mpr (hδ b).le, (hδ b).le⟩, selfCuffCollar_zero b z⟩
  have hs' : c.target ⊆ (range (selfCuff true) ∪ range (selfCuff false))ᶜ :=
    fun _ hx h => h.elim (fun ⟨z, hz⟩ => disjoint_left.mp (hdis true) hx (hz ▸ inSelf true z))
      (fun ⟨z, hz⟩ => disjoint_left.mp (hdis false) hx (hz ▸ inSelf false z))
  have hn := cut_not_connected C hC hd (eqY.symm ▸ thetaCut_euler c hc h0 hs')
  rw [eqY] at hn
  have cov := thetaCut_component_cover c hc h0 hs'
  intro he
  change Y = connectedComponentIn Y (c (1, 1)) ∪ connectedComponentIn Y (c (1, -1)) at cov
  rw [← he, union_self] at cov
  have mem : c (1, 1) ∈ Y := by
    rintro (h | ⟨z, hz⟩)
    · exact hs' (c.map_source (hc ▸ mem_univ _)) h
    · exact zero_ne_one (congrArg Prod.snd
        ((c.toOpenPartialHomeomorph.isOpenEmbedding hc).injective ((h0 z).trans hz)))
  done

end ExoticS4.KnotBar.ProductBar.ThetaBand
