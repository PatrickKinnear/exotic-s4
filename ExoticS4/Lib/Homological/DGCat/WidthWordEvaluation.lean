module

public import ExoticS4.Lib.Homological.DGCat.WidthWords

/-! # Evaluation of unnormalized quotient words (X 2224–2228)

Evaluate a word on a module by alternating its ordinary arrow action
with the specified old-object operators. The parity on each outer arrow
accounts for the suspension of the positive-word summand of the cone.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.WidthWords

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 16

open Strict Bimodule GComplex TensorProduct DirectSum Classical

variable {k : Type} [CommRing k] {C : DGCat k} {P Q : C.Obj → Prop}
    (j : ∀ c, P c → Q c)

local notation "𝒪" => C.fullSubcategory P
local notation "𝒟" => C.fullSubcategory Q
local notation "𝒥" => fullSubcategoryMap (C := C) j
local notation "𝒲" => DGFunctor.widthCofiber 𝒥 (diagonal 𝒟)
local notation "ℒ" => fun a => DGFunctor.restrictLeft 𝒥 (DGCat.yoneda 𝒟 a)

variable (N : (C.fullSubcategory Q).LeftModule)
    (H : ∀ c : Subtype P, Module.End k (N.obj ⟨c.val, j c.val c.property⟩).V)

/-- Evaluate the next arrow and separator on an evaluated tail. -/
def separated (a b : (𝒟).Obj) (c : (𝒪).Obj) :
    ((𝒟).Hom ((𝒥).obj c) b).V →ₗ[k]
      ((N.obj a).V →ₗ[k] (N.obj ((𝒥).obj c)).V) →ₗ[k] ((N.obj a).V →ₗ[k] (N.obj b).V) :=
  ((LinearMap.llcomp k _ _ _).comp
    ((N.actL ((𝒥).obj c) b).comp ((𝒟).Hom ((𝒥).obj c) b).sgn)).compl₂
    (LinearMap.llcomp k _ _ _ (H c))

/-- Recursive evaluation through the internal old objects of a word. -/
def tail (a : (𝒟).Obj) : ∀ s (c : (𝒪).Obj),
    (barT (ℒ a) s c).V →ₗ[k] ((N.obj a).V →ₗ[k] (N.obj ((𝒥).obj c)).V)
  | 0, c => N.actL a ((𝒥).obj c)
  | s + 1, c => toModule k (𝒪).Obj _ fun d =>
      TensorProduct.lift ((separated j N H a ((𝒥).obj c) d).compl₂ (tail a s d))

/-- Evaluate all words of one positive bar length. -/
def layer (a b : (𝒟).Obj) (s : ℕ) :
    (barLayer ((𝒥).restrictRight ((𝒟).coyoneda b)) (ℒ a) s).V →ₗ[k]
      ((N.obj a).V →ₗ[k] (N.obj b).V) :=
  toModule k (𝒪).Obj _ fun d =>
    TensorProduct.lift ((separated j N H a b d).compl₂ (tail j N H a s d))

/-- Evaluate on every finite old-object string, extending the original action
on words with no separator (X 2227). -/
def eval (a b : (𝒟).Obj) : ((𝒲).obj a b).V →ₗ[k] ((N.obj a).V →ₗ[k] (N.obj b).V) :=
  (toModule k ℕ _ (layer j N H a b)).coprod (N.actL a b)

theorem eval_original (a b : (𝒟).Obj) (g : ((𝒟).Hom a b).V) :
    WidthWords.eval j N H a b ((original j a b).f g) = N.actL a b g :=
  (congrArg (· + N.actL a b g) (map_zero (toModule k ℕ _ (layer j N H a b)))).trans (zero_add _)

end ExoticS4.DGCat.WidthWords
