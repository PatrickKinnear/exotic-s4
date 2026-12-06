module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-!
# Orders of mixed derivatives at a discrete valuation

For two derivations preserving the valuation ring, their determinant on `t, f`
loses at most one from the sum of the orders. The determinant with a
uniformizer is a derivation tangent to its zero and preserves every order.
These bounds supply the differentiation estimates at the normalized
Weierstrass charts of X 1253–1265.
-/

public section

namespace ExoticS4.Characters

variable {K R : Type*} [Field K] [CommRing R] [Algebra R K]
variable (v : AddValuation K (WithTop ℤ))

private theorem valuation_intCast_nonneg (n : ℤ) : 0 ≤ v (n : K) := by
  have hn (m : ℕ) : 0 ≤ v (m : K) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      exact v.map_le_add ih (by simp)
  cases n with
  | ofNat m => simpa using hn m
  | negSucc m =>
    rw [Int.cast_negSucc, v.map_neg]
    simpa using hn (m + 1)

private theorem valuation_uniformizer_zpow {π : K} (hπ : v π = 1) (n : ℤ) :
    v (π ^ n) = (n : WithTop ℤ) := by
  cases n with
  | ofNat m => simp [v.map_pow, hπ]
  | negSucc m =>
    change v (π ^ (-(↑(m + 1 : ℕ) : ℤ))) = ((-(↑(m + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ)
    rw [zpow_neg, zpow_natCast, v.map_inv, v.map_pow, hπ]
    simp

/-- A bound on the derivative of a unit and a bound one higher on the
derivative of a uniformizer imply the corresponding estimate on the field. -/
theorem valuation_derivation_order (D : Derivation R K K) {π : K} (hπ : v π = 1)
    (j : ℤ) (hunit : ∀ u, v u = 0 → (j : WithTop ℤ) ≤ v (D u))
    (hDπ : ((j + 1 : ℤ) : WithTop ℤ) ≤ v (D π)) (f : K) :
    v f + (j : WithTop ℤ) ≤ v (D f) := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hf)
  let u := f / π ^ m
  have hπ0 : π ≠ 0 := by
    rintro rfl
    simp at hπ
  have hvpow := valuation_uniformizer_zpow v hπ
  have hu : v u = 0 := by simp [u, v.map_div, hvpow, ← hm]
  have hfu : f = π ^ m * u := by
    rw [mul_comm, div_mul_cancel₀ _ (zpow_ne_zero _ hπ0)]
  have hcalc : D f = π ^ m * D u + u * ((m : K) * π ^ (m - 1) * D π) := by
    conv_lhs => rw [hfu]
    simp only [D.leibniz, D.leibniz_zpow, smul_eq_mul, zsmul_eq_mul]
    ring
  rw [hcalc, ← hm]
  apply v.map_le_add
  · rw [v.map_mul, hvpow]
    exact add_le_add_right (hunit u hu) _
  · simp only [v.map_mul, hu, zero_add, hvpow]
    calc
      _ = (0 : WithTop ℤ) + ((m - 1 : ℤ) : WithTop ℤ) + ((j + 1 : ℤ) : WithTop ℤ) := by
        rw [zero_add, ← WithTop.coe_add, ← WithTop.coe_add]
        congr 1
        omega
      _ ≤ _ := add_le_add (add_le_add_left (valuation_intCast_nonneg v m) _) hDπ

/-- Two derivations evaluated alternately on the base and fibre coordinates. -/
def mixedDerivation (d δ : Derivation R K K) (t : K) : Derivation R K K :=
  d t • δ - δ t • d

@[simp] theorem mixedDerivation_apply (d δ : Derivation R K K) (t f : K) :
    mixedDerivation d δ t f = d t * δ f - δ t * d f := by
  simp [mixedDerivation, smul_eq_mul]

/-- Translating the base coordinate by a ground-field scalar preserves the determinant. -/
@[simp] theorem mixedDerivation_sub_algebraMap (d δ : Derivation R K K) (t : K) (c : R) :
    mixedDerivation d δ (t - algebraMap R K c) = mixedDerivation d δ t := by
  simp [mixedDerivation]

variable (d δ : Derivation R K K)
variable (hd : ∀ x, 0 ≤ v x → 0 ≤ v (d x)) (hδ : ∀ x, 0 ≤ v x → 0 ≤ v (δ x))

include hd hδ

/-- The determinant at an integral base coordinate preserves the valuation ring. -/
theorem mixedDerivation_integral {t f : K} (ht : 0 ≤ v t) (hf : 0 ≤ v f) :
    0 ≤ v (mixedDerivation d δ t f) := by
  rw [mixedDerivation_apply]
  apply v.map_le_sub <;> rw [v.map_mul]
  · exact add_nonneg (hd t ht) (hδ f hf)
  · exact add_nonneg (hδ t ht) (hd f hf)

/-- At a zero of order `e` of the base coordinate, the determinant increases
the order of every rational function by at least `e - 1`. Subtracting a
common constant from the base coordinate leaves the determinant unchanged. -/
theorem mixedDerivation_order {π t : K} (hπ : v π = 1) {e : ℤ}
    (ht : v t = (e : WithTop ℤ)) (f : K) :
    v f + ((e - 1 : ℤ) : WithTop ℤ) ≤ v (mixedDerivation d δ t f) := by
  have hπ' : 0 ≤ v π := by simp [hπ]
  have hder (D : Derivation R K K) (hD : ∀ x, 0 ≤ v x → 0 ≤ v (D x)) :
      ((e - 1 : ℤ) : WithTop ℤ) ≤ v (D t) := by
    have H := valuation_derivation_order v D hπ (-1)
      (fun u hu ↦ le_trans (by decide : ((-1 : ℤ) : WithTop ℤ) ≤ 0) (hD u hu.ge))
      (by simpa using hD π hπ') t
    simpa [ht, sub_eq_add_neg, WithTop.coe_add] using H
  apply valuation_derivation_order v _ hπ
  · intro u hu
    rw [mixedDerivation_apply]
    apply v.map_le_sub <;> rw [v.map_mul]
    · exact (hder d hd).trans (le_add_of_nonneg_right (hδ u hu.ge))
    · exact (hder δ hδ).trans (le_add_of_nonneg_right (hd u hu.ge))
  · have H := valuation_derivation_order v (mixedDerivation d δ π) hπ 0
      (fun u hu ↦ mixedDerivation_integral v d δ hd hδ hπ' hu.ge)
      (by simp [mul_comm]) t
    have hswap : mixedDerivation d δ t π = -mixedDerivation d δ π t := by
      simp only [mixedDerivation_apply]
      ring
    rw [hswap, v.map_neg]
    simpa [ht] using H

end ExoticS4.Characters
