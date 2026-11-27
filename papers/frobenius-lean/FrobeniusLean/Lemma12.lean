import Mathlib

/-!
# Lemma 1.2: the algebraic steps

Formalisation of the commutative-algebra content of the proof of Lemma 1.2 of
G. Garkusha, *Frobenius and perfection in framed motives*, namely of the identity (1.2)

  `θ_{p,X} ≃ p · ⟨-1⟩_X` in `ℤF₁(X, X)`.

Throughout, `p` is a prime and `A` is a commutative ring of characteristic `p`. Think of
`A = 𝒪(X)` for an affine `X`, or of `A = 𝒪(X)[λ]` for the homotopy parameter `λ`.
The framed correspondences, supports, étale neighbourhoods and homotopies themselves are
*not* formalised here: each statement below is the algebraic fact used at the indicated step
of the proof.

* Step 1 (`t^p ⇝ t^p - t`): `X_pow_sub_X_eq_prod`, `pow_eq_self_iff`,
  `monic_X_pow_sub_C_mul_X`, `free_zeroScheme`, `finite_zeroScheme`, `finrank_zeroScheme`.
* Step 2 (additivity): `isCoprime_sections`.
* Step 3 (translation): `pow_sub_self_eq_prod`, `sub_pow_sub_sub_eq`, `isCoprime_sections`.
* Step 4 (local index `-1`): `pow_pred_eq_one_iff`, `neg_mul_one_sub_pow_pred`,
  `homotopy_endpoints`, `span_unit_mul_neg`.
* Lemma 1.1 with `a = b = -1` (used for `v² = s²`): `elementary_cube_sq`.

Pinned to Mathlib `v4.36.0`.
-/

open Polynomial

namespace FrobeniusLean

/-- The structure map `𝔽_p → A` of a ring of characteristic `p`. -/
abbrev ofZMod (p : ℕ) (A : Type*) [CommRing A] [CharP A p] : ZMod p →+* A :=
  ZMod.castHom (dvd_refl p) A

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Step 1 -/

/-- Step 1 over `𝔽_p`: `X ^ p - X = ∏_{c ∈ 𝔽_p} (X - c)`. -/
theorem X_pow_sub_X_eq_prod_zmod :
    (X ^ p - X : (ZMod p)[X]) = ∏ c : ZMod p, (X - C c) := by
  have hp1 : 1 < p := hp.out.one_lt
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hmonic : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (degree_X_le.trans_lt (by exact_mod_cast hp1))
  have hdeg : (X ^ p - X : (ZMod p)[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
    exact natDegree_X_le.trans_lt hp1
  have hcard : Multiset.card (X ^ p - X : (ZMod p)[X]).roots =
      (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hroots, hdeg, Finset.card_val, Finset.card_univ, ZMod.card]
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  rw [hroots] at h
  rw [Finset.prod_eq_multiset_prod]
  exact h.symm

section CharP

variable {A : Type*} [CommRing A] [CharP A p]

/-- Step 1: in `A[t]` one has `t ^ p - t = ∏_{c ∈ 𝔽_p} (t - c)`. So at `λ = 1` the support of
the homotopy `t ^ p - λ t` is the union of the sections `t = c`, `c ∈ 𝔽_p`. -/
theorem X_pow_sub_X_eq_prod :
    (X ^ p - X : A[X]) = ∏ c : ZMod p, (X - C (ofZMod p A c)) := by
  have h := congrArg (Polynomial.map (ofZMod p A)) (X_pow_sub_X_eq_prod_zmod (p := p))
  simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod,
    Polynomial.map_C] using h

/-- Step 3: `s ^ p - s = ∏_{c ∈ 𝔽_p} (s - c)` for every `s ∈ A`. With `A = 𝒪(X)[λ][t]` and
`s = t - λ c` this is the factorisation `f_{c,λ} = ∏_{a ∈ 𝔽_p} (t - λ c - a)`. -/
theorem pow_sub_self_eq_prod (s : A) : s ^ p - s = ∏ c : ZMod p, (s - ofZMod p A c) := by
  have h := congrArg (Polynomial.eval s) (X_pow_sub_X_eq_prod (p := p) (A := A))
  simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_C] using h

/-- Step 3, endpoint `λ = 1`: `(s - c) ^ p - (s - c) = s ^ p - s` for `c ∈ 𝔽_p`, because
`c ^ p = c`. With `s = t` this gives `f_{c,1} = t ^ p - t`. -/
theorem sub_pow_sub_sub_eq (s : A) (c : ZMod p) :
    (s - ofZMod p A c) ^ p - (s - ofZMod p A c) = s ^ p - s := by
  rw [sub_pow_char, ← map_pow, ZMod.pow_card]
  ring

/-- Steps 2 and 3: for `b ≠ b'` in `𝔽_p` the sections `t = a + b` and `t = a + b'` of `𝔸¹_A` are
disjoint, i.e. their ideals are comaximal. For `a = 0` these are the sections `t = c`; for
`A = 𝒪(X)[λ]` and `a = λ c` they are the graph `t = λ c` (`b = 0`) and the pieces of `D_c`. -/
theorem isCoprime_sections (a : A) {b b' : ZMod p} (h : b ≠ b') :
    IsCoprime (X - C (a + ofZMod p A b)) (X - C (a + ofZMod p A b')) := by
  apply isCoprime_X_sub_C_of_isUnit_sub
  rw [add_sub_add_left_eq_sub, ← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map (ofZMod p A)

section Domain

variable {K : Type*} [CommRing K] [IsDomain K] [CharP K p]

/-- Step 1 (pointwise): over a domain of characteristic `p`, `t ^ p = t` if and only if
`t ∈ 𝔽_p`. Applied to residue fields, this identifies the support of `t ^ p - t`. -/
theorem pow_eq_self_iff (t : K) : t ^ p = t ↔ ∃ c : ZMod p, t = ofZMod p K c := by
  constructor
  · intro ht
    have h := pow_sub_self_eq_prod (p := p) t
    rw [ht, sub_self, eq_comm, Finset.prod_eq_zero_iff] at h
    obtain ⟨c, -, hc⟩ := h
    exact ⟨c, sub_eq_zero.mp hc⟩
  · rintro ⟨c, rfl⟩
    rw [← map_pow, ZMod.pow_card]

/-- Step 4 (pointwise): over a domain of characteristic `p`, `u ^ (p - 1) = 1` if and only if
`u ∈ 𝔽_p^×`. So `w = 1 - u ^ (p - 1)` vanishes exactly on the sections `u = c`, `c ≠ 0`. -/
theorem pow_pred_eq_one_iff (u : K) :
    u ^ (p - 1) = 1 ↔ ∃ c : ZMod p, c ≠ 0 ∧ u = ofZMod p K c := by
  have hp1 : p - 1 ≠ 0 := by
    have := hp.out.one_lt
    omega
  constructor
  · intro hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_pow hp1] at hu
      exact zero_ne_one hu
    have hup : u ^ p = u := by
      rw [← mul_pow_sub_one hp.out.ne_zero u, hu, mul_one]
    obtain ⟨c, rfl⟩ := (pow_eq_self_iff (p := p) u).mp hup
    refine ⟨c, ?_, rfl⟩
    rintro rfl
    exact hu0 (map_zero _)
  · rintro ⟨c, hc, rfl⟩
    rw [← map_pow, ZMod.pow_card_sub_one_eq_one hc, map_one]

end Domain

end CharP

/-! ### Finiteness in Step 1 -/

section ZeroScheme

variable {R : Type*} [CommRing R]

/-- Step 1: `t ^ n - l t` is monic when `n > 1`. -/
theorem monic_X_pow_sub_C_mul_X (l : R) {n : ℕ} (hn : 1 < n) :
    (X ^ n - C l * X : R[X]).Monic :=
  monic_X_pow_sub ((degree_C_mul_X_le l).trans_lt (by exact_mod_cast hn))

theorem natDegree_X_pow_sub_C_mul_X [Nontrivial R] (l : R) {n : ℕ} (hn : 1 < n) :
    (X ^ n - C l * X : R[X]).natDegree = n := by
  rw [natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
  exact ((natDegree_C_mul_le l X).trans natDegree_X_le).trans_lt hn

/-- Step 1: with `R = 𝒪(X)[λ]`, `l = λ` and `n = p`, the zero scheme `Spec R[t]/(t ^ p - λ t)`
of the homotopy `f_λ` is free over `X × 𝔸¹`. -/
theorem free_zeroScheme (l : R) {n : ℕ} (hn : 1 < n) :
    Module.Free R (AdjoinRoot (X ^ n - C l * X : R[X])) :=
  (monic_X_pow_sub_C_mul_X l hn).free_adjoinRoot

/-- Step 1: the zero scheme of `f_λ` is finite over `X × 𝔸¹`. -/
theorem finite_zeroScheme (l : R) {n : ℕ} (hn : 1 < n) :
    Module.Finite R (AdjoinRoot (X ^ n - C l * X : R[X])) :=
  (monic_X_pow_sub_C_mul_X l hn).finite_adjoinRoot

/-- Step 1: the rank of `R[t]/(t ^ n - l t)` over `R` is `n`; for `n = p` this is the degree `p`
of the homotopy. -/
theorem finrank_zeroScheme [Nontrivial R] (l : R) {n : ℕ} (hn : 1 < n) :
    Module.finrank R (AdjoinRoot (X ^ n - C l * X : R[X])) = n := by
  rw [(AdjoinRoot.powerBasis' (monic_X_pow_sub_C_mul_X l hn)).finrank,
    AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C_mul_X l hn]

end ZeroScheme

/-! ### Step 4 and Lemma 1.1 -/

section Step4

variable {B : Type*} [CommRing B]

/-- Step 4: `-u (1 - u ^ (n - 1)) = u ^ n - u`. For `n = p` the right side is the framing
`u ^ p - u` of `τ₀`, and `w = 1 - u ^ (p - 1)` is the unit factor. -/
theorem neg_mul_one_sub_pow_pred {n : ℕ} (hn : n ≠ 0) (u : B) :
    -u * (1 - u ^ (n - 1)) = u ^ n - u := by
  linear_combination mul_pow_sub_one hn u

/-- Step 4: the endpoints `μ = 0` and `μ = 1` of the framing `-u (1 - μ u ^ (p - 1))` of `H`
are `-u` (the framing of `⟨-1⟩`) and `u ^ p - u` (the framing of `τ₀`). -/
theorem homotopy_endpoints {n : ℕ} (hn : n ≠ 0) (u : B) :
    -u * (1 - 0 * u ^ (n - 1)) = -u ∧ -u * (1 - 1 * u ^ (n - 1)) = u ^ n - u := by
  refine ⟨by ring, ?_⟩
  rw [one_mul]
  exact neg_mul_one_sub_pow_pred hn u

/-- Step 4: if `w` is a unit then `(w · (-u)) = (u)`. On `W = D(w_μ)` this shows that the
framing `w_μ · (-u)` of `H` has zero scheme `{u = 0}`. -/
theorem span_unit_mul_neg (u w : B) (hw : IsUnit w) :
    Ideal.span {w * -u} = Ideal.span {u} := by
  rw [Ideal.span_singleton_mul_left_unit hw, Ideal.span_singleton_neg]

/-- Lemma 1.1 for `a = b = -1`: `diag(-1, -1) = (e₁₂(1) e₂₁(-1) e₁₂(1))²` is a product of
elementary matrices over every commutative ring. -/
theorem elementary_cube_sq :
    ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) B) * !![1, 0; -1, 1] * !![1, 1; 0, 1]) ^ 2 =
      !![-1, 0; 0, -1] := by
  simp only [sq, Matrix.mul_fin_two]
  norm_num

end Step4

end FrobeniusLean
