import WithMathlib.Final
import WithMathlib.Canonical
import WithMathlib.MixedQuotient

/-!
# Canonical comparison for the split extension

The input no longer needs a choice of an isomorphism identifying the unit.
The projection itself has a distinguished adjunct. It remains to prove that
this one comparison is an isomorphism for the intended derived extension
of scalars. The restricted quotient isomorphism is already constructed.
-/
open CategoryTheory DerivedCategory
noncomputable section
namespace Han
open Hochschild Realisation Line Encoding

attribute [local instance] HasDerivedCategory.standard
universe z

namespace Realisation
open Restrictions

variable {k A S : Type} [Field k] [Ring A] [Algebra k A] [Ring S] [Algebra k S]
    (i : S →ₐ[k] A) (q : A →ₐ[k] S) (hq : q.comp i = AlgHom.id k S)
    {L : DerivedCategory (Mixed k A S) ⥤ DerivedCategory (Bimod k S)}
    (adj : L ⊣ (R q).mapDerivedCategory)

/-- The comparison from derived base change of A to S. -/
def baseArrow :
    (singleFunctor _ 0 ⋙ (G i).mapDerivedCategory ⋙ L).obj (diagonal k A) ⟶
      (singleFunctor _ 0).obj (diagonal k S) :=
  Canonical.comparison adj
    ((singleFunctor _ 0 ⋙ (G i).mapDerivedCategory).map
      (Coefficients.projection k A (RingHom.ker q.toRingHom)))
    (derivedMixedQuotientIso i q hq)

variable {T : DerivedCategory (Bimod k S) ⥤ DerivedCategory (Bimod k S)}
    {tr : DerivedCategory (Bimod k S) ⥤ DerivedCategory (ModuleCat.{0} k)}
    {K : Projection.Calculus.{z}} {p : Projection.Witness K}

def inputOfBaseArrow (hi : IsIso (baseArrow i q hq adj))
    (ct : PreservesConnective T) (cr : PreservesConnective tr)
    (m : Tower.Model p T tr
      ((singleFunctor _ 0 ⋙ (G i).mapDerivedCategory ⋙ L).obj (diagonal k A)))
    (b : Comparisons k A S (RingHom.ker q.toRingHom) T tr
      ((singleFunctor _ 0 ⋙ (G i).mapDerivedCategory ⋙ L).obj (diagonal k A))
      ((singleFunctor _ 0 ⋙ (G i).mapDerivedCategory ⋙ L).obj
        (Coefficients.quotientModule k A (RingHom.ker q.toRingHom)))
      ((singleFunctor _ 0 ⋙ (G i).mapDerivedCategory ⋙ L).obj
        (Coefficients.idealModule k A (RingHom.ker q.toRingHom)))) :
    Input k A S (RingHom.ker q.toRingHom) (G i) (R q) L T tr p := by
  unfold baseArrow at hi
  let f := (singleFunctor _ 0 ⋙ (G i).mapDerivedCategory).map
    (Coefficients.projection k A (RingHom.ker q.toRingHom))
  let u := derivedMixedQuotientIso i q hq
  exact ⟨adj, Canonical.unitIso adj f u, Canonical.unit_eq adj f u, ct, cr, m, b⟩

end Realisation

variable (k : Type) [Field k] {B : Type} [Ring B] [Algebra k B]
    {d : ℕ} {Q : Fin (d+1) → Type} [∀ i, AddCommGroup (Q i)]
    [∀ i, Module B (Q i)] [∀ i, Module Bᵐᵒᵖ (Q i)]
    [∀ i, SMulCommClass B Bᵐᵒᵖ (Q i)] [∀ i, Module k (Q i)]
    [∀ i, IsScalarTower k B (Q i)] [∀ i, IsScalarTower k Bᵐᵒᵖ (Q i)]
    (c : Encoding.Complex B Q)
    {L : DerivedCategory (Restrictions.Mixed k (A c) (S B d)) ⥤
      DerivedCategory (Bimod k (S B d))}
    [L.CommShift ℤ] [L.IsTriangulated]
    {T : DerivedCategory (Bimod k (S B d)) ⥤ DerivedCategory (Bimod k (S B d))}
    [T.Additive] [T.CommShift ℤ]
    {tr : DerivedCategory (Bimod k (S B d)) ⥤ DerivedCategory (ModuleCat.{0} k)}
    [tr.Additive] [tr.CommShift ℤ]
    {K : Projection.Calculus.{z}} {p : Projection.Witness K}

variable [FiniteDimensional k B] [∀ i, FiniteDimensional k (Q i)]


/-- The strongest entry point. The exact argument is visible in the types
of adj, hi, ct, cr, m and b. None of these arguments has a default value. -/
theorem canonical_counterexample_if {I : Type*} [Fintype I] {e : I → B} {rank : I → ℕ}
    (he : CompleteOrthogonalIdempotents e) (hb : Quiver.Ranked e rank)
    (bound : ∀ i, rank i < 4) (hs : ∀ i (x : B), ∃ t : k, e i * x * e i = t • e i)
    (adj : L ⊣ (Restrictions.R (Restrictions.projection k c)).mapDerivedCategory)
    (hi : IsIso (baseArrow (Restrictions.inclusion k c) (Restrictions.projection k c)
      (Restrictions.projection_inclusion k c) adj))
    (ct : PreservesConnective T) (cr : PreservesConnective tr)
    (m : Tower.Model p T tr
      ((singleFunctor _ 0 ⋙ (Restrictions.G (Restrictions.inclusion k c)).mapDerivedCategory ⋙ L).obj
        (diagonal k (A c))))
    (b : Comparisons k (A c) (S B d) (squareIdeal c) T tr
      ((singleFunctor _ 0 ⋙ (Restrictions.G (Restrictions.inclusion k c)).mapDerivedCategory ⋙ L).obj
        (diagonal k (A c)))
      ((singleFunctor _ 0 ⋙ (Restrictions.G (Restrictions.inclusion k c)).mapDerivedCategory ⋙ L).obj
        (Coefficients.quotientModule k (A c) (squareIdeal c)))
      ((singleFunctor _ 0 ⋙ (Restrictions.G (Restrictions.inclusion k c)).mapDerivedCategory ⋙ L).obj
        (Coefficients.idealModule k (A c) (squareIdeal c)))) :
    FiniteDimensional k (A c) ∧
    projectiveDimension (Coinvariants.quotientModule (squareIdeal c)) = ⊤ ∧
    Dimension.leftGlobalDimension (A c) = ⊤ ∧
    ∀ n : ℕ, 0 < n → Subsingleton (HH k (A c) n) :=
  derived_counterexample_if k c he hb bound hs
    (inputOfBaseArrow (Restrictions.inclusion k c) (Restrictions.projection k c)
      (Restrictions.projection_inclusion k c) adj hi ct cr m b)

end Han
