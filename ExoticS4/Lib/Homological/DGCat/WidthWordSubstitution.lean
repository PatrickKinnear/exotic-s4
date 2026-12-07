module

public import ExoticS4.Lib.Homological.DGCat.WidthWordEvaluation
public import ExoticS4.Lib.Homological.DGCat.WidthWordGenerators

/-! # Substitution in the old-object quotient words (X 2224–2228) -/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.WidthWords

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 16

open Strict Bimodule GComplex TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k} {P Q : C.Obj → Prop}
    (j : ∀ c, P c → Q c)

local notation "𝒪" => C.fullSubcategory P
local notation "𝒟" => C.fullSubcategory Q
local notation "𝒥" => fullSubcategoryMap (C := C) j
local notation "𝒲" => DGFunctor.widthCofiber 𝒥 (diagonal 𝒟)
local notation "ℒ" => fun a => DGFunctor.restrictLeft 𝒥 (DGCat.yoneda 𝒟 a)

local notation "ℳ" => fun b => DGFunctor.restrictRight 𝒥 (DGCat.coyoneda 𝒟 b)

open DirectSum Classical

/-- Extensionality on original arrows and on all pure outer tensors. -/
theorem word_ext (a b : (𝒟).Obj) {V : Type} [AddCommGroup V] [Module k V]
    {f g : ((𝒲).obj a b).V →ₗ[k] V}
    (base : ∀ x, f ((original j a b).f x) = g ((original j a b).f x))
    (pos : ∀ s c u v, f (nonemptyWord j a b s (layerGen (ℳ b) (barT (ℒ a) s) c u v)) =
      g (nonemptyWord j a b s (layerGen (ℳ b) (barT (ℒ a) s) c u v))) : f = g :=
  let i := LinearMap.inl k (barTensor (ℳ b) (ℒ a)).V ((𝒟).Hom a b).V
  have eqn : f ∘ₗ i = g ∘ₗ i := barTensor_ext (M := ℳ b) (L := ℒ a) fun s w =>
    LinearMap.congr_fun (layerW_ext (M := ℳ b) (W := barT (ℒ a) s)
      (f := f ∘ₗ nonemptyWord j a b s) (g := g ∘ₗ nonemptyWord j a b s) (pos s)) w
  LinearMap.ext fun ⟨x,y⟩ => (congrArg f (show (x,0) + (0,y) = (x,y) by simp)).symm.trans
    ((map_add f _ _).trans ((congrArg₂ (· + ·) (LinearMap.congr_fun eqn x) (base y)).trans
      ((map_add g _ _).symm.trans (congrArg g (show (x,0) + (0,y) = (x,y) by simp)))))

variable (N : (C.fullSubcategory Q).LeftModule)
    (H : ∀ c : Subtype P, Module.End k (N.obj ⟨c.val, j c.val c.property⟩).V)

/-- The evaluator on an entire positive layer. -/
theorem eval_nonempty (a b : (𝒟).Obj) (s : ℕ) (x : (barLayer (ℳ b) (ℒ a) s).V) :
    eval j N H a b (nonemptyWord j a b s x) = layer j N H a b s x :=
  (congrArg₂ (· + ·) (toModule_lof k (φ := layer j N H a b) s x)
    (map_zero (N.actL a b))).trans (add_zero _)

/-- Evaluation of a pure outer tensor keeps the suspension sign. -/
theorem eval_word (a b : (𝒟).Obj) (s : ℕ) (c : (𝒪).Obj) (f) (x) (y) :
    eval j N H a b (nonemptyWord j a b s (layerGen (ℳ b) (barT (ℒ a) s) c f x)) y =
      N.actL ((𝒥).obj c) b (((𝒟).Hom ((𝒥).obj c) b).sgn f) (H c (tail j N H a s c x y)) :=
  congrArg (fun v : (N.obj a).V →ₗ[k] (N.obj b).V => v y) ((eval_nonempty j N H a b s _).trans
    ((toModule_lof k (φ := fun d =>
      TensorProduct.lift ((separated j N H a b d).compl₂ (tail j N H a s d))) c (f ⊗ₜ[k] x)).trans
      (TensorProduct.lift.tmul _ _)))

/-- Evaluation intertwines left multiplication by every original arrow,
including on positive words (X 2227). -/
theorem eval_post (a b e : (𝒟).Obj) (g : ((𝒟).Hom b e).V) (z : ((𝒲).obj a b).V) :
    eval j N H a e (((𝒲).left a).actL b e g z) =
      (N.actL b e g).comp (eval j N H a b z) := by
  let left := eval j N H a e ∘ₗ ((𝒲).left a).actL b e g
  let right := (LinearMap.llcomp k _ _ _ (N.actL b e g)) ∘ₗ eval j N H a b
  have same : left = right := by
    apply word_ext
    · intro x
      have nat := (((𝒥).widthCounit (diagonal 𝒟)).cofiberIncl.natural_left a b e g x)
      change eval j N H a e (((𝒲).left a).actL b e g ((original j a b).f x)) =
        (N.actL b e g).comp (eval j N H a b ((original j a b).f x))
      rw [show ((𝒲).left a).actL b e g ((original j a b).f x) =
        (original j a e).f ((𝒟).compL a b e g x) from nat.symm, eval_original, eval_original]
      exact LinearMap.ext fun y => (N.actL_actL a b e x g y).symm
    · intro s c f x
      apply LinearMap.ext
      intro y
      change eval j N H a e (((𝒲).left a).actL b e g _) y =
        N.actL b e g (eval j N H a b _ y)
      rw [post_word, eval_word, eval_word, DGCat.sgn_compL, GComplex.sgn_sgn]
      exact (N.actL_actL _ _ _ _ _ _).symm
  exact LinearMap.congr_fun same z

/-- Concatenation on the actual Hom carriers, extending original composition. -/
def compose (a b c : (𝒟).Obj) :
    ((𝒲).obj b c).V →ₗ[k] ((𝒲).obj a b).V →ₗ[k] ((𝒲).obj a c).V :=
  eval j ((𝒲).left a) (insert j a) b c

/-- Substitution sends the formal old contraction to the supplied operator. -/
theorem eval_epsilon (c : (𝒪).Obj) (y : (N.obj ((𝒥).obj c)).V) :
    eval j N H ((𝒥).obj c) ((𝒥).obj c) (epsilon j c) y = H c y := by
  unfold epsilon
  rw [insert_original, eval_word, DGCat.sgn_id, LeftModule.id_actL]
  exact congrArg (H c) (N.id_actL _ y)

/-- Multiplication by the canonical contraction on an arbitrary word gives
the specified contracting homotopy (X 2227). -/
theorem compose_epsilon (a : (𝒟).Obj) (c : (𝒪).Obj) (z : ((𝒲).obj a ((𝒥).obj c)).V) :
    compose j a ((𝒥).obj c) ((𝒥).obj c) (epsilon j c) z = insert j a c z :=
  eval_epsilon j ((𝒲).left a) (insert j a) c z

/-- Original composition, including the original Hom map, is preserved. -/
theorem compose_originals (a b c : (𝒟).Obj) (f : ((𝒟).Hom b c).V) (g : ((𝒟).Hom a b).V) :
    compose j a b c ((original j b c).f f) ((original j a b).f g) =
      (original j a c).f ((𝒟).compL a b c f g) :=
  (LinearMap.congr_fun (eval_original j ((𝒲).left a) (insert j a) b c f) _).trans
    (((𝒥).widthCounit (diagonal 𝒟)).cofiberIncl.natural_left a b c f g).symm

/-- An original left factor reassociates past any two words (X 2227). -/
theorem compose_post (a b c d : (𝒟).Obj) (f : ((𝒟).Hom c d).V)
    (z : ((𝒲).obj b c).V) (x : ((𝒲).obj a b).V) :
    compose j a b d (((𝒲).left b).actL c d f z) x =
      ((𝒲).left a).actL c d f (compose j a b c z x) :=
  LinearMap.congr_fun (eval_post j ((𝒲).left a) (insert j a) b c d f z) x

end ExoticS4.DGCat.WidthWords
