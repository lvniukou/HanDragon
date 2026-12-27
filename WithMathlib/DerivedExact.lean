import WithMathlib.HorseshoeData
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence

/-!
# Exactness of the three left-derived terms of a horseshoe

An additive functor preserves the splitting in each degree. The resulting
short exact sequence of complexes gives an exact sequence of homology
objects, which we identify with the three left-derived objects.
-/

open CategoryTheory
namespace Han

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasProjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

section
variable (F : C ⥤ D) [F.Additive]

/-- The zero chain map lifts the zero morphism in every pair of resolutions. -/
scoped instance leftDerived_preservesZeroMorphisms (n : ℕ) :
    (F.leftDerived n).PreservesZeroMorphisms where
  map_zero X Y := by
    rw [F.leftDerived_map_eq n 0 (P := projectiveResolution X)
      (Q := projectiveResolution Y) 0 (by simp), Functor.map_zero,
      Limits.zero_comp, Limits.comp_zero]

/-- Exactness at the middle left-derived object, including degree zero. -/
theorem horseshoe_exact (E : ShortComplex C) (T : HorseshoeData E) (n : ℕ) :
    (E.map (F.leftDerived n)).Exact := by
  let S := (ShortComplex.mk T.f T.g T.zero).map (F.mapHomologicalComplex _)
  have hS : S.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact S
      (fun i => ((T.split i).map F).shortExact)
  let e : E.map (F.leftDerived n) ≅ S.map (HomologicalComplex.homologyFunctor D _ n) :=
    ShortComplex.isoMk (T.P.isoLeftDerivedObj F n) (T.Q.isoLeftDerivedObj F n)
      (T.R.isoLeftDerivedObj F n)
      (ProjectiveResolution.isoLeftDerivedObj_hom_naturality E.f T.P T.Q T.f
        (by simpa using HomologicalComplex.congr_hom T.wf 0) F n).symm
      (ProjectiveResolution.isoLeftDerivedObj_hom_naturality E.g T.Q T.R T.g
        (by simpa using HomologicalComplex.congr_hom T.wg 0) F n).symm
  exact (ShortComplex.exact_iff_of_iso e).mpr (hS.homology_exact₂ n)

end

/-- The module-valued form expresses exactness as equality of submodules. -/
theorem horseshoe_range_eq_ker {R : Type u'} [Ring R]
    (F : C ⥤ ModuleCat.{v'} R) [F.Additive] (E : ShortComplex C)
    (T : HorseshoeData E) (n : ℕ) :
    LinearMap.range ((F.leftDerived n).map E.f).hom =
      LinearMap.ker ((F.leftDerived n).map E.g).hom :=
  (horseshoe_exact F E T n).moduleCat_range_eq_ker

end Han
