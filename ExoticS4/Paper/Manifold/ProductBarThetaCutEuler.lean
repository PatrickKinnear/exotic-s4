import ExoticS4.Paper.Manifold.ProductBarThetaComponents

/-! # Euler characteristic of the actual theta cut (X l.1619–1624) -/

open Set Topology OAI.AlgebraicTopology.AugmentedSingular

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

open private puncturedAnnulus euler_puncturedAnnulus from
  ExoticS4.Paper.Manifold.ProductBarCollaredEnd

/-- Removing the centre of an open annulus from a surface preserves its
rational Euler characteristic (X l.1619–1624). -/
private theorem euler_cut_circle {X : Type} [TopologicalSpace X] [T2Space X]
    (c : Circle × ℝ → X) (hc : IsOpenEmbedding c) (e : ℤ) :
    HasEulerCharacteristic ℚ X e ↔
      HasEulerCharacteristic ℚ ↥(range (fun z : Circle => c (z, 0)))ᶜ e := by
  let A := (range fun z : Circle => c (z, 0))ᶜ
  have hA : IsOpen A := (isCompact_range
    (hc.continuous.comp (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hcov : univ ⊆ interior A ∪ interior (range c) := by
    rw [hA.interior_eq, hc.isOpen_range.interior_eq]
    exact fun x _ => (em (x ∈ range fun z : Circle => c (z, 0))).symm.imp id
      (fun ⟨z, hz⟩ => ⟨(z, 0), hz⟩)
  have hB := HasEulerCharacteristic.homeomorph hc.isEmbedding.toHomeomorph
    StandardMarking.euler_cuff
  let f := hc.isEmbedding.homeomorphOfSubsetRange
    (show A ∩ range c ⊆ range c from inter_subset_right)
  have pre : c ⁻¹' (A ∩ range c) = puncturedAnnulus := by
    ext p
    obtain ⟨z, t⟩ := p
    simp [A, puncturedAnnulus, mem_range, hc.injective.eq_iff, Prod.mk.injEq, eq_comm]
  have hi := HasEulerCharacteristic.homeomorph ((Homeomorph.setCongr pre.symm).trans f)
    euler_puncturedAnnulus
  exact ⟨fun h => by simpa using HasEulerCharacteristic.left_of_cover hcov hB hi h,
    fun h => by simpa using HasEulerCharacteristic.open_cover hcov h hB hi⟩

private theorem euler_cut_within {X : Type} [TopologicalSpace X] [T2Space X]
    (W : Set X) (c : Circle × ℝ → X) (hc : IsOpenEmbedding c) (hw : ∀ q, c q ∈ W)
    (e : ℤ) (he : HasEulerCharacteristic ℚ W e) :
    HasEulerCharacteristic ℚ ↥(W \ range (fun z : Circle => c (z, 0))) e := by
  let f (q : Circle × ℝ) : W := ⟨c q, hw q⟩
  have hf : IsOpenEmbedding f :=
    ⟨hc.isEmbedding.codRestrict W hw, (hc.isOpenMap.codRestrict hw).isOpen_range⟩
  have h := (euler_cut_circle f hf e).mp he
  let G := W \ range (fun z : Circle => c (z, 0))
  let k := IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (show G ⊆ range ((↑) : W → X) from Subtype.range_coe.symm ▸ sdiff_subset)
  have eq : ((↑) : W → X) ⁻¹' G = (range fun z : Circle => f (z, 0))ᶜ := by
    ext x
    simp [G, f, mem_range, Subtype.ext_iff]
  exact HasEulerCharacteristic.homeomorph ((Homeomorph.setCongr eq.symm).trans k) h

/-- The two self cuts preserve the Euler characteristic of the closed
rounded boundary (X l.1619–1624). -/
theorem selfCut_euler :
    HasEulerCharacteristic ℚ ↥(range (selfCuff true) ∪ range (selfCuff false))ᶜ (-2) := by
  have emb (b : Bool) := (selfCuffCollar b).toOpenPartialHomeomorph.isOpenEmbedding
    (selfCuffCollar_source b)
  have strip (b : Bool) (q : Circle × ℝ) : selfCuffCollar b q ∈ (selfStrip b : Set _) :=
    selfCuffCollar_target b ▸ (selfCuffCollar b).map_source (by simp)
  have h := (euler_cut_circle _ (emb true) (-2)).mp roundedBoundary_euler
  have hsub (q : Circle × ℝ) : selfCuffCollar false q ∉ range (selfCuff true) := by
    rintro ⟨z, hz⟩
    exact disjoint_left.mp selfStrips_disjoint ((selfCuffCollar_zero true z).trans hz ▸
      strip true (z, 0)) (strip false q)
  change HasEulerCharacteristic ℚ ↥(range (fun z : Circle => selfCuffCollar true (z, 0)))ᶜ (-2) at h
  have cen (b : Bool) : (fun z : Circle => selfCuffCollar b (z, 0)) = selfCuff b :=
    funext (selfCuffCollar_zero b)
  rw [cen] at h
  have h' := euler_cut_within (range (selfCuff true))ᶜ _ (emb false) hsub (-2) h
  change HasEulerCharacteristic ℚ ↥((range (selfCuff true))ᶜ \
    range (fun z : Circle => selfCuffCollar false (z, 0))) (-2) at h'
  rw [cen] at h'
  exact HasEulerCharacteristic.homeomorph (Homeomorph.setCongr (by ext x; simp)) h'

/-- The complement of the three actual circles on the rounded surface has
Euler characteristic minus two before identifying its components (X l.1619–1624). -/
theorem thetaCut_euler {d : C(Circle, RoundedBoundary)} (c : Collar) (hc : c.source = univ)
    (h0 : ∀ z : Circle, c (z, 0) = d z)
    (hself : c.target ⊆ (range (selfCuff true) ∪ range (selfCuff false))ᶜ) :
    HasEulerCharacteristic ℚ ↥(range (selfCuff true) ∪ range (selfCuff false) ∪ range d)ᶜ
      (-2) := by
  have h := euler_cut_within _ c (c.toOpenPartialHomeomorph.isOpenEmbedding hc)
    (fun q => hself (c.map_source (hc ▸ mem_univ q))) (-2) selfCut_euler
  rw [show (fun z : Circle => c (z, 0)) = d from funext h0] at h
  exact HasEulerCharacteristic.homeomorph (Homeomorph.setCongr (by ext x; simp)) h

end ExoticS4.KnotBar.ProductBar.ThetaBand
