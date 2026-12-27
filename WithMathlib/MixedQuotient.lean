import WithMathlib.Restrictions
import WithMathlib.Coefficients
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The quotient as an A–S bimodule

When p ∘ i = id, the first isomorphism theorem identifies A/ker(p) with S.
Restrict the right action on the quotient along i and the left action on S
along p. The identification is then A–S linear and extends to the derived
categories via the degree-zero embeddings.
-/

open CategoryTheory TensorProduct MulOpposite DerivedCategory

noncomputable section
namespace Han.Restrictions
open Hochschild Coefficients

variable {k A S : Type} [Field k] [Ring A] [Ring S] [Algebra k A] [Algebra k S]
  (i : S →ₐ[k] A) (p : A →ₐ[k] S) (hp : p.comp i = AlgHom.id k S)

private def quotientAddEquiv :
    (G i).obj (quotientModule k A (RingHom.ker p.toRingHom)) ≃+
      (R p).obj (diagonal k S) :=
  (RingHom.quotientKerEquivOfRightInverse (f := p.toRingHom) (g := i)
    (fun s => DFunLike.congr_fun hp s)).toAddEquiv

/-- The first isomorphism theorem with both restricted actions. -/
def mixedQuotientEquiv :
    (G i).obj (quotientModule k A (RingHom.ker p.toRingHom)) ≃ₗ[A ⊗[k] Sᵐᵒᵖ]
      (R p).obj (diagonal k S) where
  __ := quotientAddEquiv i p hp
  map_smul' z x := by
    change quotientAddEquiv i p hp (z • x) = z • quotientAddEquiv i p hp x
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [zero_smul (A ⊗[k] Sᵐᵒᵖ) x, map_zero, zero_smul (A ⊗[k] Sᵐᵒᵖ) (quotientAddEquiv i p hp x)]
    | tmul a s =>
      obtain ⟨x⟩ := x
      change A at x
      have hs : p (i s.unop) = s.unop := DFunLike.congr_fun hp _
      change p (a * (x * i s.unop)) = p a * (p x * s.unop)
      rw [map_mul, map_mul, hs]
    | add z w hz hw => rw [add_smul, map_add, hz, hw, add_smul]

/-- The quotient of the restricted diagonal is the restricted diagonal of S. -/
def mixedQuotientIso :
    (G i).obj (quotientModule k A (RingHom.ker p.toRingHom)) ≅
      (R p).obj (diagonal k S) :=
  (mixedQuotientEquiv i p hp).toModuleIso

@[simp]
theorem mixedQuotientIso_hom_apply (a : A) :
    (mixedQuotientIso i p hp).hom
      (Coefficients.projection k A (RingHom.ker p.toRingHom) a) = p a := rfl

@[simp]
theorem mixedQuotientIso_inv_apply (s : S) :
    (mixedQuotientIso i p hp).inv s =
      Coefficients.projection k A (RingHom.ker p.toRingHom) (i s) := rfl

/-- The algebra projection viewed as a map of A–S bimodules. -/
def mixedProjection : (G i).obj (diagonal k A) ⟶ (R p).obj (diagonal k S) :=
  (G i).map (Coefficients.projection k A (RingHom.ker p.toRingHom)) ≫
    (mixedQuotientIso i p hp).hom

@[simp]
theorem mixedProjection_apply (a : A) : mixedProjection i p hp a = p a := rfl

section
universe w₁ w₂ w₃
variable [HasDerivedCategory.{w₁} (ModuleCat.{0} (Env k A))]
  [HasDerivedCategory.{w₂} (ModuleCat.{0} (Env k S))]
  [HasDerivedCategory.{w₃} (Mixed k A S)]

/-- Restriction of the degree-zero quotient in the derived category. -/
def derivedMixedQuotientIso :
    (singleFunctor _ 0 ⋙ (G i).mapDerivedCategory).obj
      (quotientModule k A (RingHom.ker p.toRingHom)) ≅
    (R p).mapDerivedCategory.obj ((singleFunctor _ 0).obj (diagonal k S)) :=
  ((G i).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (singleFunctor _ 0).mapIso (mixedQuotientIso i p hp) ≪≫
    ((R p).mapDerivedCategorySingleFunctor 0).symm.app _

/-- In degree zero, the quotient map followed by this identification
is the image of the algebra projection under the single functor. -/
@[reassoc]
theorem derivedMixedQuotientIso_projection :
    (singleFunctor _ 0 ⋙ (G i).mapDerivedCategory).map
        (Coefficients.projection k A (RingHom.ker p.toRingHom)) ≫
      (derivedMixedQuotientIso i p hp).hom =
    ((G i).mapDerivedCategorySingleFunctor 0).hom.app (diagonal k A) ≫
      (singleFunctor _ 0).map (mixedProjection i p hp) ≫
        ((R p).mapDerivedCategorySingleFunctor 0).inv.app (diagonal k S) := by
  dsimp only [derivedMixedQuotientIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom, mixedProjection]
  rw [NatTrans.naturality_assoc, Functor.comp_map (G i) (singleFunctor _ 0),
    Functor.map_comp, Category.assoc]

end
end Han.Restrictions
