module

public import ExoticS4.Lib.Homological.DGCat.WidthWords

/-! # Generators of the old-object quotient words (X 2224–2228) -/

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

/-- The length summand with one outer separator and `s` internal separators. -/
def nonemptyWord (a b : (𝒟).Obj) (s : ℕ) :
    (barLayer (ℳ b) (ℒ a) s).V →ₗ[k] ((𝒲).obj a b).V :=
  (barLayerIncl (ℳ b) (ℒ a) s).prod 0

private theorem insert_pair (a : (𝒟).Obj) (c : (𝒪).Obj)
    (x : (barTensor ((𝒪).coyoneda c) (ℒ a)).V) (y : ((𝒟).Hom a ((𝒥).obj c)).V) :
    insert j a c (x,y) =
      (@HAdd.hAdd (barTensor ((𝒪).coyoneda c) (ℒ a)).V _ _ _
        (-(coyonedaK (ℒ a) c x)) ((coyonedaUnit (ℒ a) c).f y), 0) := rfl

/-- On the original summand the specified contraction inserts the old identity. -/
theorem insert_original (a : (𝒟).Obj) (c : (𝒪).Obj) (x : ((𝒟).Hom a ((𝒥).obj c)).V) :
    insert j a c ((original j a ((𝒥).obj c)).f x) =
      nonemptyWord j a ((𝒥).obj c) 0
        (layerGen (ℳ ((𝒥).obj c)) (ℒ a).obj c ((𝒟).id ((𝒥).obj c)) x) :=
  (insert_pair j a c 0 x).trans (congrArg (fun t => (t,0))
    ((congrArg (fun t : (barTensor ((𝒪).coyoneda c) (ℒ a)).V =>
      -t + (coyonedaUnit (ℒ a) c).f x) (map_zero (coyonedaK (ℒ a) c))).trans
      ((congrArg (· + (coyonedaUnit (ℒ a) c).f x) neg_zero).trans (zero_add _))))

/-- The formal contraction morphism at this particular old object (X 2227). -/
def epsilon (c : (𝒪).Obj) : ((𝒲).obj ((𝒥).obj c) ((𝒥).obj c)).V :=
  insert j ((𝒥).obj c) c ((original j _ _).f ((𝒟).id ((𝒥).obj c)))

theorem epsilon_deg (c : (𝒪).Obj) : epsilon j c ∈ ((𝒲).obj ((𝒥).obj c) ((𝒥).obj c)).deg (-1) 0 := by
  unfold epsilon
  rw [insert_original]
  exact ⟨((𝒥).relativeAugSection ((𝒟).yoneda ((𝒥).obj c)) c).deg_le 0 0 ((𝒟).id_deg ((𝒥).obj c)),
    zero_mem _⟩

theorem d_epsilon (c : (𝒪).Obj) :
    ((𝒲).obj ((𝒥).obj c) ((𝒥).obj c)).d (epsilon j c) =
      (original j _ _).f ((𝒟).id ((𝒥).obj c)) := by
  have closed := (original j ((𝒥).obj c) ((𝒥).obj c)).map_closed ((𝒟).id_closed ((𝒥).obj c))
  simpa only [epsilon, closed, map_zero, add_zero] using
    d_insert j ((𝒥).obj c) c ((original j _ _).f ((𝒟).id ((𝒥).obj c)))

local notation "ℬ" => Bimodule.restrictTarget (diagonal 𝒟) 𝒥
local notation "ℱ" => Bimodule.ofFunctor 𝒥

/-- Left composition by an original arrow acts at the outermost endpoint,
with the cone suspension sign (X 2227). -/
theorem post_word (a b e : (𝒟).Obj) (c : (𝒪).Obj) (s : ℕ)
    (g : ((𝒟).Hom b e).V) (f : ((𝒟).Hom ((𝒥).obj c) b).V) (x : (barT (ℒ a) s c).V) :
    ((𝒲).left a).actL b e g (nonemptyWord j a b s (layerGen (ℳ b) (barT (ℒ a) s) c f x)) =
      nonemptyWord j a e s (layerGen (ℳ e) (barT (ℒ a) s) c
        ((𝒟).compL ((𝒥).obj c) b e (((𝒟).Hom b e).sgn g) f) x) :=
  Prod.ext (BarReassociate.assocInsert_natural ℬ ℱ a s c x b e (((𝒟).Hom b e).sgn g) f).symm
    (map_zero ((𝒟).compL a b e g))

end ExoticS4.DGCat.WidthWords
