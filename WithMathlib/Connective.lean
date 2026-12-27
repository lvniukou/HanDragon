import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Connective objects of the derived category

With cohomological indexing, a connective object has zero cohomology
in all positive degrees. This is the nonpositive part of the canonical
t-structure.
-/

open CategoryTheory CategoryTheory.Limits DerivedCategory
namespace Han

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]

/-- Vanishing in all strictly positive cohomological degrees. -/
def Connective (X : DerivedCategory C) : Prop :=
  ∀ i : ℤ, 0 < i → IsZero ((homologyFunctor C i).obj X)

/-- Preservation of connective objects, with no shift compatibility assumed. -/
def PreservesConnective (F : DerivedCategory C ⥤ DerivedCategory D) : Prop :=
  ∀ X, Connective X → Connective (F.obj X)

theorem connective_iff_isLE (X : DerivedCategory C) :
    Connective X ↔ X.IsLE 0 :=
  (DerivedCategory.isLE_iff X 0).symm

/-- Every object of the heart placed in degree zero is connective. -/
theorem connective_single (X : C) : Connective ((singleFunctor C 0).obj X) :=
  (connective_iff_isLE _).mpr inferInstance

theorem preservesConnective_iff_isLE (F : DerivedCategory C ⥤ DerivedCategory D) :
    PreservesConnective F ↔ ∀ X, X.IsLE 0 → (F.obj X).IsLE 0 := by
  simp only [PreservesConnective, connective_iff_isLE]

/-- A functor preserving the upper bounds of the canonical t-structures
preserves connective objects. -/
theorem preservesConnective_of_isLE (F : DerivedCategory C ⥤ DerivedCategory D)
    (h : ∀ (X : DerivedCategory C) (n : ℤ), X.IsLE n → (F.obj X).IsLE n) :
    PreservesConnective F :=
  (preservesConnective_iff_isLE F).mpr (fun X => h X 0)

end Han
