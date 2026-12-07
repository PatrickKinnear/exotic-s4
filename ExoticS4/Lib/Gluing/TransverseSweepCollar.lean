module

public import ExoticS4.Lib.Gluing.SweepGeometry
public import ExoticS4.Lib.Annular.FamilyCollarCorrection
public import TauCeti.Geometry.Manifold.Diffeomorph.Family

/-! # Straightening a framed sweep collar at a marked foot

X 2229–2237 invokes the plain-wire assertion of F 2485–2496. Keeping
height as a coordinate and taking the two framing functions as transverse
coordinates straightens the entire defining germ at one transverse foot.
A product throughout a prescribed slab also constrains its outer faces.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepGeometry.LiftedPresentation

open Set Filter
open scoped Manifold ContDiff Topology

variable {M : Type} [TopologicalSpace M] {T : ThomModel} {G : SweepGeometry M T}
    (p : G.LiftedPresentation) (t : Fin G.numCuts)

local notation "𝕋" => ModelWithCorners.prod (𝓡 1) (𝓡 1)
local notation "𝕊" => 𝓘(ℝ, SweepNormal)

/-- In the height and framing coordinates the wire is the zero section.
The same coordinates retain the values of the defining germ off the wire.
Here smoothness is on an open patch, as needed for a smooth inverse
(F 2485–2496, X 2233–2236). -/
theorem framedChart {m : WithTop ℕ∞} (hm : 1 ≤ m) {s : ℝ} (trans : p.Transverse t s) {i} (x : p.feet t s i)
    {U : Set (ℝ × (Circle × Circle))} (hU : IsOpen U) (hx : (s, x.val) ∈ U)
    (smooth : ContMDiffOn (𝓘(ℝ).prod 𝕋) 𝕊 m (fun z => p.sliceFrame t z.1 z.2) U) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod 𝕋) (𝓘(ℝ).prod 𝕊) m
      (fun z : ℝ × (Circle × Circle) => (z.1, p.sliceFrame t z.1 z.2)) (s, x.val) :=
  TauCeti.isLocalDiffeomorphAt_fst_prodMk smooth hU hx BoundarylessManifold.isInteriorPoint
    hm ((ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
      (A := mfderiv 𝕋 𝕊 (p.sliceFrame t s) x.val) rfl).2 ((trans i).2 x x.property).2)

/-- At any prescribed finite differentiability order the stated framing
and slice transversality alone give product coordinates at each actual
marked foot (X 2229–2235, F 2485–2492). -/
theorem framedChart_atFoot (m : ℕ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (trans : p.Transverse t s) {i} (x : p.feet t s i) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod 𝕋) (𝓘(ℝ).prod 𝕊) (m+1)
      (fun z : ℝ × (Circle × Circle) => (z.1, p.sliceFrame t z.1 z.2)) (s, x.val) := by
  let _ := G.charted
  let _ := G.smooth
  have source : (x.val, s) ∈ (G.collar t).source := G.collar_source t ▸ ⟨mem_univ _, hs⟩
  have swap : ContMDiffAt (𝓘(ℝ).prod 𝕋) ((𝕋).prod 𝓘(ℝ)) ∞
      (fun z : ℝ × (Circle × Circle) => (z.2,z.1)) (s,x.val) :=
    contMDiffAt_snd.prodMk contMDiffAt_fst
  have collar : ContMDiffAt (𝓘(ℝ).prod 𝕋) (𝓡 3) ∞
      (fun z : ℝ × (Circle × Circle) => G.collar t (z.2,z.1)) (s,x.val) :=
    ((G.collar t).contMDiffOn.contMDiffAt ((G.collar t).open_source.mem_nhds source)).comp
      (f := fun z : ℝ × (Circle × Circle) => (z.2,z.1)) (s,x.val) swap
  have frame : ContMDiffAt (𝓘(ℝ).prod 𝕋) 𝓘(ℝ,E2) ∞
      (fun z : ℝ × (Circle × Circle) => p.surface.f (G.collar t (z.2,z.1))) (s,x.val) :=
    (p.framed i _ x.property).1.comp
      (f := fun z : ℝ × (Circle × Circle) => G.collar t (z.2,z.1)) (s,x.val) collar
  have smooth : ContMDiffAt (𝓘(ℝ).prod 𝕋) 𝕊 ∞ (fun z => p.sliceFrame t z.1 z.2)
      (s,x.val) := G.normalCoordinates.contDiff.contMDiff.contMDiffAt.comp
      (f := fun z : ℝ × (Circle × Circle) => p.surface.f (G.collar t (z.2,z.1))) (s,x.val) frame
  obtain ⟨U,hU,hsm⟩ := (contMDiffAt_iff_contMDiffOn_nhds (n := (m+1 : ℕ)) (by simp)).mp
    (smooth.of_le (by simp))
  obtain ⟨V,hVU,hV,hx⟩ := mem_nhds_iff.mp hU
  exact framedChart p t (by simp) trans x hV hx (hsm.mono hVU)

/-- Once the source chart is centred and framed, the supported correction of
#1077 removes its transition on a neighbourhood. The corrected *actual*
defining map has the reference germ and the same normal derivative
(X 2229–2236, F 2485–2492). -/
theorem corrected_sliceFrame {f : ℝ × SweepNormal → SweepNormal} {W : Set ℝ} {r : ℝ}
    (A : Annular.FamilyCollarCorrection.Correction f W r) {s : ℝ} (hs : s ∈ W)
    (chart : SweepNormal → Circle × Circle) (ref : SweepNormal → SweepNormal)
    (frame : EqOn (fun v => p.sliceFrame t s (chart v)) (fun v => ref (f (s,v)))
      (Metric.closedBall 0 r)) {v : SweepNormal} (hv : v ∈ Metric.ball 0 r) :
    let e := A.changeChart s
    let corrected := fun y => p.sliceFrame t s (chart (e.symm y))
    corrected =ᶠ[𝓝 (e v)] ref ∧ fderiv ℝ corrected (e v) = fderiv ℝ ref (e v) := by
  let e := A.changeChart s
  have near : ∀ᶠ y in 𝓝 (e v), e.symm y ∈ Metric.ball 0 r :=
    e.symm.continuous.continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds ((e.symm_apply_apply v).symm ▸ hv))
  have germ : (fun y => p.sliceFrame t s (chart (e.symm y))) =ᶠ[𝓝 (e v)] ref := near.mono (fun y hy =>
    (frame (Metric.ball_subset_closedBall hy)).trans
      (congrArg ref (((A.inner s hs (Metric.ball_subset_closedBall hy)).symm).trans
        (e.apply_symm_apply y))))
  exact ⟨germ, germ.fderiv_eq⟩

/-- A straightening fixed on both original outer faces can only produce
plain wires if their feet already agree in the prescribed coordinates
(X 2229–2237, F 2485–2496). This tests each colour separately. -/
theorem feet_eq_of_sameFaces_identityBand {q : G.LiftedPresentation}
    (plain : q.IdentityBand t) {u v : ℝ} (hu : u ∈ Icc (-(1/2):ℝ) (1/2))
    (hv : v ∈ Icc (-(1/2):ℝ) (1/2)) (first : p.SameFace q t u) (last : p.SameFace q t v)
    (i : Fin G.numColors) : p.feet t u i = p.feet t v i := by
  have same (r : ℝ) (e : p.SameFace q t r) (z : Circle × Circle) :
      z ∈ p.feet t r i ↔ z ∈ q.feet t r i :=
    let y := G.collar t (z,r)
    have slice : y ∈ G.slice t r := ⟨(z,r), ⟨mem_univ _, rfl⟩, rfl⟩
    have eqn := Set.ext_iff.mp (congrFun e.1 i) y
    by simpa only [configuration, feet, mem_ofPred_eq, mem_inter_iff, slice, and_true, y] using eqn
  exact Set.ext fun z => (same u first z).trans (((plain i).1 z u hu).trans
    (((plain i).1 z v hv).symm.trans (same v last z).symm))

end ExoticS4.SweepGeometry.LiftedPresentation
