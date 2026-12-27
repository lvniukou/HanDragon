import WithMathlib.DerivedTower
import WithMathlib.Connective
import WithMathlib.Bridge
import WithMathlib.UnitSplit

/-! In this route, the ordinary homology and trace homology of the tower
are the Mathlib homology functors on actual derived categories. The only
quotient comparisons below concern the two coefficients J and A/J,
and the regular bimodule of S. -/
open CategoryTheory CategoryTheory.Limits DerivedCategory
noncomputable section
namespace Han.Realisation
open Hochschild Coefficients Tower

universe z w v
variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory.{w} C]

theorem iter_connective (T : DerivedCategory C ⥤ DerivedCategory C)
    (ht : PreservesConnective T) {X : DerivedCategory C} (hx : Connective X) (n : ℕ) :
    Connective (iter T X n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact ht _ ih

theorem pointed_zero {R : Type} [Ring R] (V : ModuleCat.{0} R) :
    Recurrence.IsZero (Dimension.pointed V) ↔ IsZero V := by
  rw [ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun h => ⟨fun x y => (h x).trans (h y).symm⟩, fun h x => h.elim x 0⟩

abbrev Bimod (k S : Type) [Field k] [Ring S] [Algebra k S] :=
  ModuleCat.{0} (Env k S)

variable (k A S : Type) [Field k] [Ring A] [Algebra k A] [Ring S] [Algebra k S]
  (J : Ideal A) [J.IsTwoSided]
  [HasDerivedCategory.{1} (Bimod k S)] [HasDerivedCategory.{1} (ModuleCat.{0} k)]

/-- The remaining change-of-rings isomorphisms. X, Y, Z are the images
of the diagonal, quotient and ideal under left base change, respectively. -/
structure Comparisons (T : DerivedCategory (Bimod k S) ⥤ DerivedCategory (Bimod k S))
    (tr : DerivedCategory (Bimod k S) ⥤ DerivedCategory (ModuleCat.{0} k))
    (X Y Z : DerivedCategory (Bimod k S)) where
  identify : Z ≅ T.obj Y
  tor : ∀ d : ℕ, Recurrence.Iso (Dimension.pointed (Coinvariants.derived J d))
    (Dimension.pointed ((homologyFunctor (Bimod k S) (-(d : ℤ))).obj Y))
  regular : ∀ d : ℕ, HH k S d ≅
    (homologyFunctor (ModuleCat.{0} k) (-(d : ℤ))).obj (tr.obj X)
  ideal : ∀ d : ℕ, withCoefficients k A (idealModule k A J) d ≅
    (homologyFunctor (ModuleCat.{0} k) (-(d : ℤ))).obj (tr.obj Z)
  quotient : ∀ d : ℕ, withCoefficients k A (quotientModule k A J) d ≅
    (homologyFunctor (ModuleCat.{0} k) (-(d : ℤ))).obj (tr.obj Y)

variable {k A S J} {K : Projection.Calculus.{z}} {p : Projection.Witness K}
   {T : DerivedCategory (Bimod k S) ⥤ DerivedCategory (Bimod k S)}
   {tr : DerivedCategory (Bimod k S) ⥤ DerivedCategory (ModuleCat.{0} k)}
   {X Y Z : DerivedCategory (Bimod k S)}
   [T.Additive] [T.CommShift ℤ] [tr.Additive] [tr.CommShift ℤ]

theorem criterion (m : Model p T tr X) (b : Comparisons k A S J T tr X Y Z)
    (e : Y ≅ X ⊞ (Z⟦(1 : ℤ)⟧)) (cx : Connective X) (cy : Connective Y)
    (ct : PreservesConnective T) (cr : PreservesConnective tr)
    (base : ∀ n : ℕ, 0 < n → Subsingleton (HH k S n)) :
    projectiveDimension (Coinvariants.quotientModule J) = ⊤ ∧
    Dimension.leftGlobalDimension A = ⊤ ∧
    ∀ n : ℕ, 0 < n → Subsingleton (HH k A n) := by
  let e' : Y ≅ X ⊞ ((T.obj Y)⟦(1 : ℤ)⟧) :=
    e ≪≫ biprod.mapIso (Iso.refl X) ((shiftFunctor _ (1 : ℤ)).mapIso b.identify)
  have pd : projectiveDimension (Coinvariants.quotientModule J) = ⊤ := by
    apply Dimension.projectiveDimension_eq_top (Coinvariants.functor J)
    intro a
    obtain ⟨d, hd, h⟩ := unbounded m e' (iter_connective T ct cx) a
    refine ⟨d,hd,fun hz => h ?_⟩
    exact (pointed_zero _).mp ((b.tor d).zero_iff.mp ((pointed_zero _).mpr hz))
  refine ⟨pd, Dimension.leftGlobalDimension_eq_top _ pd, ?_⟩
  have ht := trace_vanish m e'
    (fun n => cr _ (iter_connective T ct cy (n+1)) 1 (by decide))
    (fun d hd => IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr (base d hd))
      (b.regular d).symm)
  intro d hd
  apply Bridge.vanish_of_outer k A J d
  · apply ModuleCat.isZero_iff_subsingleton.mp
    exact IsZero.of_iso (ht 1 d (by omega))
      (b.ideal d ≪≫ (tr ⋙ homologyFunctor _ (-(d : ℤ))).mapIso b.identify)
  · apply ModuleCat.isZero_iff_subsingleton.mp
    exact IsZero.of_iso (ht 0 d (by omega)) (b.quotient d)

end Han.Realisation
