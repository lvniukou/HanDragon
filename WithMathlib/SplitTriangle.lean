import WithMathlib.Coefficients
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Splitting a distinguished triangle after applying a functor

For a distinguished triangle X → S → Y → X[1], a retraction of S → Y and
the boundary map are the two projections of an isomorphism Y ≅ S ⊞ X[1].
For coefficients we only require the retraction after applying the functor.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Pretriangulated

noncomputable section
namespace Han

universe u v u' v' w

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

section
variable (T : Triangle D) (hT : T ∈ distTriang D) (r : T.obj₃ ⟶ T.obj₂)
  (hr : T.mor₂ ≫ r = 𝟙 T.obj₂)

include hT hr in
/-- Compare the rotated triangle to the biproduct triangle, using the
identity on both outer terms. -/
theorem splitTriangle_isIso : IsIso (biprod.lift r T.mor₃) := by
  have h₁ : T.mor₁ = 0 := by
    rw [← comp_id T.mor₁, ← hr, ← assoc, comp_distTriang_mor_zero₁₂ T hT, zero_comp]
  let φ : T.rotate ⟶ binaryBiproductTriangle T.obj₂ (T.obj₁⟦(1 : ℤ)⟧) :=
    { hom₁ := 𝟙 T.obj₂
      hom₂ := biprod.lift r T.mor₃
      hom₃ := 𝟙 (T.obj₁⟦(1 : ℤ)⟧)
      comm₁ := by
        change T.mor₂ ≫ biprod.lift r T.mor₃ = 𝟙 T.obj₂ ≫ biprod.inl
        ext
        · simp [hr]
        · simp [comp_distTriang_mor_zero₂₃ T hT]
      comm₂ := by
        change T.mor₃ ≫ 𝟙 _ = biprod.lift r T.mor₃ ≫ biprod.snd
        simp
      comm₃ := by
        change (-T.mor₁⟦(1 : ℤ)⟧') ≫ (𝟙 T.obj₂)⟦(1 : ℤ)⟧' =
          𝟙 (T.obj₁⟦(1 : ℤ)⟧) ≫ 0
        simp [h₁] }
  exact isIso₂_of_isIso₁₃ φ (rot_of_distTriang T hT)
    (binaryBiproductTriangle_distinguished _ _)
    (show IsIso (𝟙 T.obj₂) by infer_instance)
    (show IsIso (𝟙 (T.obj₁⟦(1 : ℤ)⟧)) by infer_instance)

/-- The splitting determined by the chosen retraction. -/
def splitTriangleIso : T.obj₃ ≅ T.obj₂ ⊞ (T.obj₁⟦(1 : ℤ)⟧) :=
  have := splitTriangle_isIso T hT r hr
  asIso (biprod.lift r T.mor₃)

@[reassoc (attr := simp)]
lemma splitTriangleIso_fst : (splitTriangleIso T hT r hr).hom ≫ biprod.fst = r :=
  biprod.lift_fst _ _

@[reassoc (attr := simp)]
lemma splitTriangleIso_snd : (splitTriangleIso T hT r hr).hom ≫ biprod.snd = T.mor₃ :=
  biprod.lift_snd _ _

end

/-- The section need only split in the target of the triangulated functor. -/
def mapSplitTriangleIso {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (T : Triangle C) (hT : T ∈ distTriang C) (r : F.obj T.obj₃ ⟶ F.obj T.obj₂)
    (hr : F.map T.mor₂ ≫ r = 𝟙 _) :
    F.obj T.obj₃ ≅ F.obj T.obj₂ ⊞ ((F.obj T.obj₁)⟦(1 : ℤ)⟧) :=
  splitTriangleIso (F.mapTriangle.obj T) (F.map_distinguished T hT) r hr

namespace Coefficients

open Hochschild DerivedCategory

variable (k A : Type u) [Field k] [Ring A] [Algebra k A] (J : Ideal A) [J.IsTwoSided]
  [HasDerivedCategory.{w} (ModuleCat.{u} (Env k A))]

/-- Apply the splitting to the distinguished triangle from J → A → A/J.
The map A → A/J needs a retraction only after applying F. -/
def splitIso (F : DerivedCategory (ModuleCat.{u} (Env k A)) ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated]
    (r : (singleFunctor _ 0 ⋙ F).obj (quotientModule k A J) ⟶
      (singleFunctor _ 0 ⋙ F).obj (diagonal k A))
    (hr : (singleFunctor _ 0 ⋙ F).map (projection k A J) ≫ r = 𝟙 _) :
    (singleFunctor _ 0 ⋙ F).obj (quotientModule k A J) ≅
      (singleFunctor _ 0 ⋙ F).obj (diagonal k A) ⊞
      (((singleFunctor _ 0 ⋙ F).obj (idealModule k A J))⟦(1 : ℤ)⟧) :=
  mapSplitTriangleIso F _ (shortExact k A J).singleTriangle_distinguished r hr

end Coefficients
end Han
