import Mathlib

/-!
# Theorem A: the final deduction

Conditional formalisation of the last step of the proof of Theorem A (strict homotopy
invariance) of G. Garkusha, *Frobenius and perfection in framed motives*.

Mathlib has sites, sheaves and their cohomology (`Sheaf.cohomologyPresheaf`), but neither the
Nisnevich topology on `Sm/k` nor framed correspondences, so the objects of Theorem A cannot yet
be constructed in Lean. This file proves the deduction for arbitrary sites, with the inputs of
the proof as hypotheses:

* `Jk`, `JK`: the sites `(Sm/k)_Nis` and `(Sm/K)_Nis`, where `K = k^perf`;
* `𝒜 = (𝓕 ⊗ R)_Nis` on `Sm/k` and `𝒜K = 𝒜_K` on `Sm/K` (Proposition 1.7);
* `B`: base change `X ↦ X_K`; `A1 : X ↦ X × 𝔸¹` with projection `π`, and likewise over `K`;
* `e`, `he`: `(X × 𝔸¹)_K ≅ X_K × 𝔸¹_K`, compatibly with the projections;
* `c`: isomorphisms `Hⁿ(X, 𝒜) ≅ Hⁿ(X_K, 𝒜_K)`, natural in `X`; in the paper these are the
  composite of Lemma 1.8 (equation (1.12)) over `k` and over `K`, Lemma 1.9 for `X_K → X`,
  and the isomorphisms (1.11);
* `hK`: strict `𝔸¹`-invariance of `𝒜_K` over the infinite perfect field `K`
  ([GP, Theorem 1.1]; equation (1.13)).

The conclusion `StrictlyA1Invariant 𝒜 π` is the statement of Theorem A, expressed with
Mathlib's sheaf cohomology.

Pinned to Mathlib `v4.36.0`.
-/

open CategoryTheory Opposite

namespace FrobeniusLean

universe w' v u

/-- Strict `𝔸¹`-invariance of an abelian sheaf `𝒜` on a site: for every object `X` and every
`n`, pullback along the projection `π X : X × 𝔸¹ ⟶ X` is an isomorphism
`Hⁿ(X, 𝒜) ≅ Hⁿ(X × 𝔸¹, 𝒜)`. -/
def StrictlyA1Invariant {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
    (𝒜 : Sheaf J AddCommGrpCat.{v}) {A1 : C → C} (π : ∀ X, A1 X ⟶ X) : Prop :=
  ∀ (n : ℕ) (X : C), IsIso ((𝒜.cohomologyPresheaf n).map (π X).op)

variable {Ck : Type u} [Category.{v} Ck] {Jk : GrothendieckTopology Ck}
  [HasSheafify Jk AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf Jk AddCommGrpCat.{v})]
  {CK : Type u} [Category.{v} CK] {JK : GrothendieckTopology CK}
  [HasSheafify JK AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf JK AddCommGrpCat.{v})]

/-- **Theorem A, final step.** If the cohomology of `𝒜` is identified with that of `𝒜_K` after
base change, naturally in `X`, and `𝒜_K` is strictly `𝔸¹`-invariant, then so is `𝒜`. -/
theorem strictlyA1Invariant_of_perfection (B : Ck ⥤ CK)
    {A1 : Ck → Ck} (π : ∀ X, A1 X ⟶ X) {A1K : CK → CK} (πK : ∀ Y, A1K Y ⟶ Y)
    (e : ∀ X, B.obj (A1 X) ≅ A1K (B.obj X))
    (he : ∀ X, (e X).hom ≫ πK (B.obj X) = B.map (π X))
    (𝒜 : Sheaf Jk AddCommGrpCat.{v}) (𝒜K : Sheaf JK AddCommGrpCat.{v})
    (c : ∀ n, 𝒜.cohomologyPresheaf n ≅ B.op ⋙ 𝒜K.cohomologyPresheaf n)
    (hK : StrictlyA1Invariant 𝒜K πK) : StrictlyA1Invariant 𝒜 π := by
  intro n X
  -- strict invariance over `K` at `X_K`
  have h₁ : IsIso ((𝒜K.cohomologyPresheaf n).map (πK (B.obj X)).op) := hK n (B.obj X)
  -- the projection of `X × 𝔸¹`, after base change, is `(e X).hom` followed by the projection
  -- of `X_K × 𝔸¹_K`
  have h₂ : (B.op ⋙ 𝒜K.cohomologyPresheaf n).map (π X).op =
      (𝒜K.cohomologyPresheaf n).map (πK (B.obj X)).op ≫
        (𝒜K.cohomologyPresheaf n).map (e X).hom.op := by
    rw [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, ← Functor.map_comp, ← op_comp, he]
  -- transport along the natural isomorphism `c n`
  rw [NatIso.isIso_map_iff (c n), h₂]
  infer_instance

end FrobeniusLean
