import WithMathlib.DerivedCriterion
import WithMathlib.ConnectiveFunctor

/-! Assemble the actual coefficient triangle, its image under base change,
and the comparison criterion. Here G is restriction of the right action,
R is restriction of the left action, and L is the derived left adjoint to R.
The retraction and connectivity of the image of the quotient follow from
the adjunction and exactness of restriction. -/
open CategoryTheory CategoryTheory.Limits DerivedCategory
noncomputable section
namespace Han.Realisation
open Hochschild Coefficients Tower
universe z

variable (k A S : Type) [Field k] [Ring A] [Algebra k A] [Ring S] [Algebra k S]
  (J : Ideal A) [J.IsTwoSided]
  [HasDerivedCategory.{1} (Bimod k A)] [HasDerivedCategory.{1} (Bimod k S)]
  [HasDerivedCategory.{1} (ModuleCat.{0} k)]
  {C : Type 1} [Category.{0} C] [Abelian C] [HasDerivedCategory.{1} C]
  (G : Bimod k A ⥤ C) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (R : Bimod k S ⥤ C) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  (L : DerivedCategory C ⥤ DerivedCategory (Bimod k S))
  [L.CommShift ℤ] [L.IsTriangulated]
  (T : DerivedCategory (Bimod k S) ⥤ DerivedCategory (Bimod k S))
  (tr : DerivedCategory (Bimod k S) ⥤ DerivedCategory (ModuleCat.{0} k))

/-- Data left to realise for the specified algebra maps and projector.
The comparison maps are isomorphisms at the named objects. -/
structure Input {K : Projection.Calculus.{z}} (p : Projection.Witness K) where
  adj : L ⊣ R.mapDerivedCategory
  unitIso : (singleFunctor _ 0 ⋙ G.mapDerivedCategory).obj (quotientModule k A J) ≅
    R.mapDerivedCategory.obj
      (L.obj ((singleFunctor _ 0 ⋙ G.mapDerivedCategory).obj (diagonal k A)))
  unit_eq : (singleFunctor _ 0 ⋙ G.mapDerivedCategory).map (projection k A J) ≫
      unitIso.hom = adj.unit.app ((singleFunctor _ 0 ⋙ G.mapDerivedCategory).obj (diagonal k A))
  tensor_connective : PreservesConnective T
  trace_connective : PreservesConnective tr
  model : Model p T tr ((singleFunctor _ 0 ⋙ G.mapDerivedCategory ⋙ L).obj (diagonal k A))
  compare : Comparisons k A S J T tr
    ((singleFunctor _ 0 ⋙ G.mapDerivedCategory ⋙ L).obj (diagonal k A))
    ((singleFunctor _ 0 ⋙ G.mapDerivedCategory ⋙ L).obj (quotientModule k A J))
    ((singleFunctor _ 0 ⋙ G.mapDerivedCategory ⋙ L).obj (idealModule k A J))

variable {k A S J G R L T tr}
  [T.Additive] [T.CommShift ℤ] [tr.Additive] [tr.CommShift ℤ]
  {K : Projection.Calculus.{z}} {p : Projection.Witness K}

theorem Input.conclusion (a : Input k A S J G R L T tr p)
    (base : ∀ n : ℕ, 0 < n → Subsingleton (HH k S n)) :
    projectiveDimension (Coinvariants.quotientModule J) = ⊤ ∧
    Dimension.leftGlobalDimension A = ⊤ ∧
    ∀ n : ℕ, 0 < n → Subsingleton (HH k A n) := by
  have conn := (preservesConnective_mapDerivedCategory G).comp
    (preservesConnective_leftAdjoint_mapDerivedCategory R a.adj)
  exact criterion a.model a.compare
    (splitIsoOfUnit k A J G.mapDerivedCategory a.adj a.unitIso a.unit_eq)
    (conn _ (connective_single (diagonal k A)))
    (conn _ (connective_single (quotientModule k A J)))
    a.tensor_connective a.trace_connective base

end Han.Realisation
