import WithMathlib.Connective
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Functors preserving connectivity

For functors commuting with shifts, preservation of connectivity is
equivalent to right t-exactness for the canonical t-structures. A functor
induced degreewise by an exact functor preserves both halves of these
t-structures.
-/

open CategoryTheory CategoryTheory.Limits DerivedCategory
namespace Han

universe w w' w'' u u' u'' v v' v''

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasDerivedCategory.{w''} E]

theorem Connective.of_iso {X Y : DerivedCategory C} (hX : Connective X) (e : X ≅ Y) :
    Connective Y :=
  fun i hi => (hX i hi).of_iso ((homologyFunctor C i).mapIso e).symm

theorem Connective.shift_nonneg {X : DerivedCategory C} (hX : Connective X)
    (n : ℤ) (hn : 0 ≤ n) : Connective (X⟦n⟧) := by
  have : X.IsLE 0 := (connective_iff_isLE X).mp hX
  have : X.IsLE n := TStructure.t.isLE_of_le X 0 n hn
  exact (connective_iff_isLE _).mpr (TStructure.t.isLE_shift X n n 0 (add_zero n))

theorem PreservesConnective.comp {F : DerivedCategory C ⥤ DerivedCategory D}
    {G : DerivedCategory D ⥤ DerivedCategory E} (hF : PreservesConnective F)
    (hG : PreservesConnective G) : PreservesConnective (F ⋙ G) :=
  fun X hX => hG _ (hF X hX)

theorem PreservesConnective.of_iso {F G : DerivedCategory C ⥤ DerivedCategory D}
    (hF : PreservesConnective F) (e : F ≅ G) : PreservesConnective G :=
  fun X hX => (hF X hX).of_iso (e.app X)

/-- Right t-exactness is detected at the single upper bound zero. -/
theorem preservesConnective_iff_forall_isLE (F : DerivedCategory C ⥤ DerivedCategory D)
    [F.CommShift ℤ] :
    PreservesConnective F ↔
      ∀ (X : DerivedCategory C) (n : ℤ), X.IsLE n → (F.obj X).IsLE n := by
  refine ⟨fun h X n hX => ?_, preservesConnective_of_isLE F⟩
  have h₁ : (X⟦n⟧).IsLE 0 := TStructure.t.isLE_shift X n n 0 (add_zero n)
  have h₂ : (F.obj (X⟦n⟧)).IsLE 0 := (preservesConnective_iff_isLE F).mp h _ h₁
  let e : F.obj (X⟦n⟧) ≅ (F.obj X)⟦n⟧ := (F.commShiftIso n).app X
  have : ((F.obj X)⟦n⟧).IsLE 0 := TStructure.t.isLE_of_iso e 0
  exact TStructure.t.isLE_of_shift (F.obj X) n n 0 (add_zero n)

section

variable (F : C ⥤ D) [F.PreservesZeroMorphisms] (G : DerivedCategory C ⥤ DerivedCategory D)
  (e : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)

include e in
/-- A degreewise lift preserves cohomological upper bounds, since it
preserves the strict upper bound on a suitably chosen representative. -/
theorem isLE_of_degreewise (X : DerivedCategory C) (n : ℤ) (hX : X.IsLE n) :
    (G.obj X).IsLE n := by
  obtain ⟨K, a, _⟩ := hX
  exact ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K, G.mapIso a ≪≫ e.app K,
    inferInstance⟩

include e in
theorem isGE_of_degreewise (X : DerivedCategory C) (n : ℤ) (hX : X.IsGE n) :
    (G.obj X).IsGE n := by
  obtain ⟨K, a, _⟩ := hX
  exact ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K, G.mapIso a ≪≫ e.app K,
    inferInstance⟩

end

/-- The derived functor of an exact additive functor is connective. -/
theorem preservesConnective_mapDerivedCategory (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    PreservesConnective F.mapDerivedCategory :=
  preservesConnective_of_isLE _ (isLE_of_degreewise F _ F.mapDerivedCategoryFactors)

/-- By orthogonality, a left adjoint preserves connectivity exactly when
its right adjoint preserves the objects with cohomology in degrees ≥ 1.
This argument only uses the bijection on morphisms. -/
theorem preservesConnective_iff_rightAdjoint_isGE
    {F : DerivedCategory C ⥤ DerivedCategory D} {G : DerivedCategory D ⥤ DerivedCategory C}
    (adj : F ⊣ G) :
    PreservesConnective F ↔ ∀ Y, Y.IsGE 1 → (G.obj Y).IsGE 1 := by
  rw [preservesConnective_iff_isLE]
  constructor
  · intro h Y hY
    apply (TStructure.t.isGE_iff_orthogonal 0 1 (by simp) _).mpr
    intro X f hX
    apply (adj.homEquiv X Y).symm.injective
    have kill := (TStructure.t.isLE_iff_orthogonal 0 1 (by simp) _).mp (h X hX)
    exact (kill Y _ hY).trans (kill Y _ hY).symm
  · intro h X hX
    apply (TStructure.t.isLE_iff_orthogonal 0 1 (by simp) _).mpr
    intro Y f hY
    apply (adj.homEquiv X Y).injective
    have kill := (TStructure.t.isGE_iff_orthogonal 0 1 (by simp) _).mp (h Y hY)
    exact (kill X _ hX).trans (kill X _ hX).symm

/-- In particular, a left adjoint to the derived functor of an exact
functor preserves connective objects. -/
theorem preservesConnective_leftAdjoint_mapDerivedCategory
    {F : DerivedCategory C ⥤ DerivedCategory D} (G : D ⥤ C) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G.mapDerivedCategory) :
    PreservesConnective F :=
  (preservesConnective_iff_rightAdjoint_isGE adj).mpr
    (fun Y => isGE_of_degreewise G _ G.mapDerivedCategoryFactors Y 1)

end Han
