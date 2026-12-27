import WithMathlib.SplitTriangle

/-!
# A retraction from the unit of an adjunction

Suppose that under G a map f becomes the unit of L ⊣ R up to an
identification of its target. Applying L then gives a split monomorphism.
The retraction is the counit, transported along that identification.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

noncomputable section
namespace Han

universe u v u' v' u'' v'' w

variable {B : Type u'} [Category.{v'} B] {D : Type u''} [Category.{v''} D]

section
variable {C : Type u} [Category.{v} C] (G : C ⥤ B)
  {L : B ⥤ D} {R : D ⥤ B} (adj : L ⊣ R) {E E' : C}

/-- The transported counit. -/
def unitRetraction (u : G.obj E' ≅ R.obj (L.obj (G.obj E))) :
    (G ⋙ L).obj E' ⟶ (G ⋙ L).obj E :=
  L.map u.hom ≫ adj.counit.app (L.obj (G.obj E))

/-- The left triangle identity supplies the retraction equation. -/
@[reassoc]
theorem map_unitRetraction (f : E ⟶ E') (u : G.obj E' ≅ R.obj (L.obj (G.obj E)))
    (h : G.map f ≫ u.hom = adj.unit.app (G.obj E)) :
    (G ⋙ L).map f ≫ unitRetraction G adj u = 𝟙 _ := by
  rw [unitRetraction, Functor.comp_map, ← assoc, ← L.map_comp, h]
  exact adj.left_triangle_components _

end

namespace Coefficients
open Hochschild DerivedCategory

variable [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (k A : Type u) [Field k] [Ring A] [Algebra k A] (J : Ideal A) [J.IsTwoSided]
  [HasDerivedCategory.{w} (ModuleCat.{u} (Env k A))]

/-- Split the coefficient triangle via the unit at the diagonal module.
Only the composite G ⋙ L needs to be triangulated. -/
def splitIsoOfUnit (G : DerivedCategory (ModuleCat.{u} (Env k A)) ⥤ B)
    {L : B ⥤ D} {R : D ⥤ B} (adj : L ⊣ R)
    [(G ⋙ L).CommShift ℤ] [(G ⋙ L).IsTriangulated]
    (u : (singleFunctor _ 0 ⋙ G).obj (quotientModule k A J) ≅
      R.obj (L.obj ((singleFunctor _ 0 ⋙ G).obj (diagonal k A))))
    (h : (singleFunctor _ 0 ⋙ G).map (projection k A J) ≫ u.hom =
      adj.unit.app ((singleFunctor _ 0 ⋙ G).obj (diagonal k A))) :
    (singleFunctor _ 0 ⋙ G ⋙ L).obj (quotientModule k A J) ≅
      (singleFunctor _ 0 ⋙ G ⋙ L).obj (diagonal k A) ⊞
        (((singleFunctor _ 0 ⋙ G ⋙ L).obj (idealModule k A J))⟦(1 : ℤ)⟧) :=
  splitIso k A J (G ⋙ L)
    (unitRetraction (singleFunctor _ 0 ⋙ G) adj u)
    (map_unitRetraction (singleFunctor _ 0 ⋙ G) adj (projection k A J) u h)

end Coefficients
end Han
