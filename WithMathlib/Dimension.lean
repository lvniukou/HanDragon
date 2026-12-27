import Han.Transfer
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# Unbounded left derived groups force infinite projective dimension

No commutativity of the input ring is used. First we work in any abelian
category with projective resolutions. The key step is a contraction at a
single degree of an arbitrary projective resolution. Its construction uses
the class of the projection to opcycles in Mathlib's Ext.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category

namespace Han.Dimension

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

/-- If an identity is the sum of two homotopy terms, the middle is exact. -/
theorem exact_of_contraction (S : ShortComplex C)
    (a : S.X₃ ⟶ S.X₂) (b : S.X₂ ⟶ S.X₁)
    (h : S.g ≫ a + b ≫ S.f = 𝟙 S.X₂) : S.Exact := by
  rw [ShortComplex.exact_iff_iCycles_pOpcycles_zero]
  calc
    S.iCycles ≫ S.pOpcycles = S.iCycles ≫ (𝟙 S.X₂) ≫ S.pOpcycles := by simp
    _ = 0 := by
      rw [← h, Preadditive.add_comp, Preadditive.comp_add]
      simp

/-- Write a contracting homotopy in degree n+1 using only the vanishing of
Ext in degree n+1. The first map lifts the coboundary expressing the quotient
P[n+1] → opcycles[n+1]. The second lifts the complementary endomorphism. -/
theorem contraction {X : C} (P : ProjectiveResolution X) (n : ℕ)
    [HasProjectiveDimensionLE X n] :
    ∃ (a : P.complex.X n ⟶ P.complex.X (n + 1))
      (b : P.complex.X (n + 1) ⟶ P.complex.X (n + 2)),
      P.complex.d (n + 1) n ≫ a + b ≫ P.complex.d (n + 2) (n + 1) =
        𝟙 (P.complex.X (n + 1)) := by
  let := HasExt.standard C
  obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff (P.complex.pOpcycles (n + 1)) (n + 2) rfl
      (P.complex.d_pOpcycles _ _) n rfl).mp
    (Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ (n + 1) le_rfl)
  let a := Projective.factorThru g (P.complex.pOpcycles (n + 1))
  have ha : a ≫ P.complex.pOpcycles (n + 1) = g := Projective.factorThru_comp _ _
  have e : a ≫ P.complex.d (n + 1) n = g ≫ P.complex.fromOpcycles (n + 1) n := by
    rw [← ha, assoc, HomologicalComplex.p_fromOpcycles]
  let f := 𝟙 (P.complex.X (n + 1)) - P.complex.d (n + 1) n ≫ a
  have hf : f ≫ P.complex.d (n + 1) n = 0 := by
    dsimp only [f]
    rw [Preadditive.sub_comp, id_comp, assoc, e, ← assoc, hg,
      HomologicalComplex.p_fromOpcycles, sub_self]
  refine ⟨a, (P.exact_succ n).liftFromProjective f hf, ?_⟩
  have hb : (P.exact_succ n).liftFromProjective f hf ≫ P.complex.d (n + 2) (n + 1) = f :=
    (P.exact_succ n).liftFromProjective_comp f hf
  rw [hb]
  exact add_sub_cancel _ _

variable [HasProjectiveResolutions C] (F : C ⥤ D) [F.Additive]

/-- Applying an additive functor to this contraction proves exactness of the
mapped resolution in the chosen degree. Right exactness of F is unnecessary. -/
theorem leftDerived_isZero_succ (X : C) (n : ℕ) [HasProjectiveDimensionLE X n] :
    IsZero ((F.leftDerived (n + 1)).obj X) := by
  let P := projectiveResolution X
  obtain ⟨a, b, h⟩ := contraction P n
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj F (n + 1))
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  apply exact_of_contraction _ (F.map a) (F.map b)
  have he := congrArg F.map h
  rw [F.map_add, F.map_comp, F.map_comp, F.map_id] at he
  exact he

/-- Every finite projective bound is a bound on the positive left derived
degrees for every additive functor. -/
theorem leftDerived_isZero_of_lt (X : C) (n d : ℕ) [HasProjectiveDimensionLE X n]
    (hd : n < d) : IsZero ((F.leftDerived d).obj X) := by
  cases d with
  | zero => exact (Nat.not_lt_zero n hd).elim
  | succ k =>
    let : HasProjectiveDimensionLE X k :=
      hasProjectiveDimensionLT_of_ge X (n + 1) (k + 1) hd
    exact leftDerived_isZero_succ F X k

/-- A criterion in Mathlib's projective dimension, valued in WithBot ℕ∞. -/
theorem projectiveDimension_eq_top (X : C)
    (hu : ∀ b : ℕ, ∃ d : ℕ, b < d ∧ ¬ IsZero ((F.leftDerived d).obj X)) :
    projectiveDimension X = ⊤ := by
  by_contra h
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff X).mp h
  obtain ⟨d, hd, hne⟩ := hu n
  exact hne (leftDerived_isZero_of_lt F X n d hd)

section Modules

variable {A : Type u} [Ring A] {B : Type u'} [Ring B]

/-- Forget everything in a module except its elements and its zero. -/
def pointed (M : ModuleCat.{v'} B) : Recurrence.Pointed.{v'} := ⟨M, 0⟩

/-- The left global dimension at the ring's universe level. The individual
dimensions and the complete lattice are Mathlib's. -/
noncomputable def leftGlobalDimension (A : Type u) [Ring A] : WithBot ℕ∞ :=
  ⨆ M : ModuleCat.{u} A, projectiveDimension M

theorem leftGlobalDimension_eq_top (S : ModuleCat.{u} A)
    (h : projectiveDimension S = ⊤) : leftGlobalDimension A = ⊤ := by
  apply top_unique
  rw [← h]
  exact le_iSup (fun M : ModuleCat.{u} A => projectiveDimension M) S

/-- A degreewise identification with the left derived groups, allowing
different universes for the input and output modules. For the application
one takes T = S ⊗_A - and S as the left A-module given by the quotient. -/
theorem moduleCat_of_tor (S : ModuleCat.{u} A)
    (T : ModuleCat.{u} A ⥤ ModuleCat.{v'} B) [T.Additive]
    {G : Recurrence.Graded.{v}}
    (e : ∀ d, Recurrence.Iso (G d) (pointed ((T.leftDerived d).obj S)))
    (hu : Recurrence.Unbounded G) : projectiveDimension S = ⊤ := by
  apply projectiveDimension_eq_top T S
  intro b
  obtain ⟨d, hd, hn⟩ := hu b
  refine ⟨d, hd, fun hz => hn.not_zero ((e d).zero_iff.mpr ?_)⟩
  intro x
  exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim x 0

/-- The projector and recurrence results feed the actual categorical
projective dimension criterion. The coefficient functor and the pointed
comparison isomorphisms are external data. -/
theorem reduceHan_dimension {K : Projection.Calculus.{v}} {w : Projection.Witness K}
    {s : Recurrence.Setup} (I : Interpretation w s)
    (S : ModuleCat.{u} A) (T : ModuleCat.{u} A ⥤ ModuleCat.{v'} B) [T.Additive]
    (e : ∀ d, Recurrence.Iso (s.tor d) (pointed ((T.leftDerived d).obj S))) :
    projectiveDimension S = ⊤ ∧ leftGlobalDimension A = ⊤ ∧
      Recurrence.VanishesAboveZero s.hh := by
  obtain ⟨hu, hh⟩ := reduceHan I
  have hs := moduleCat_of_tor S T e hu
  exact ⟨hs, leftGlobalDimension_eq_top S hs, hh⟩

end Modules

end Han.Dimension
