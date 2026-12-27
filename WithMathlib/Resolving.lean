import WithMathlib.Dimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! An exactness criterion on a class of objects, without assuming that
the functor is exact on the ambient category. Choose projective presentations
inside the class, iterate on kernels, and compute the actual left derived
functors on this resolution. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category

noncomputable section
namespace Han.Resolving

universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C]

structure System (W : C → Prop) where
  sub : ∀ {X Y : C} (f : X ⟶ Y) [Mono f], W Y → W X
  enough : ∀ X : C, W X → ∃ (P : C) (p : P ⟶ X), Projective P ∧ Epi p ∧ W P

namespace System
variable {W : C → Prop} (R : System W)

def cover (X : Subtype W) : C := (R.enough X X.property).choose
def π (X : Subtype W) : R.cover X ⟶ X.val := (R.enough X X.property).choose_spec.choose
instance proj (X : Subtype W) : Projective (R.cover X) :=
  (R.enough X X.property).choose_spec.choose_spec.1
instance surj (X : Subtype W) : Epi (R.π X) :=
  (R.enough X X.property).choose_spec.choose_spec.2.1
omit [Abelian C] in
theorem cover_mem (X : Subtype W) : W (R.cover X) :=
  (R.enough X X.property).choose_spec.choose_spec.2.2

abbrev next (X : Subtype W) : Subtype W :=
  ⟨kernel (R.π X), R.sub (kernel.ι (R.π X)) (R.cover_mem X)⟩

def step (X : Subtype W) : R.cover (R.next X) ⟶ R.cover X :=
  R.π (R.next X) ≫ kernel.ι (R.π X)

@[reassoc (attr := simp)]
theorem step_π (X : Subtype W) : R.step X ≫ R.π X = 0 := by simp [step]

theorem step_exact (X : Subtype W) :
    (ShortComplex.mk (R.step X) (R.π X) (R.step_π X)).Exact := by
  let α : ShortComplex.mk (R.step X) (R.π X) (R.step_π X) ⟶
      ShortComplex.mk (kernel.ι (R.π X)) (R.π X) (kernel.condition _) :=
    { τ₁ := R.π (R.next X)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [step] }
  have : Epi α.τ₁ := R.surj (R.next X)
  rw [ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  apply ShortComplex.exact_of_f_is_kernel
  apply kernelIsKernel

@[reassoc (attr := simp)]
theorem step_step (X : Subtype W) : R.step (R.next X) ≫ R.step X = 0 := by
  rw [show R.step X = R.π (R.next X) ≫ kernel.ι (R.π X) from rfl]
  simp

theorem two_exact (X : Subtype W) :
    (ShortComplex.mk (R.step (R.next X)) (R.step X) (R.step_step X)).Exact := by
  let α : ShortComplex.mk (R.step (R.next X)) (R.π (R.next X)) (R.step_π _) ⟶
      ShortComplex.mk (R.step (R.next X)) (R.step X) (R.step_step X) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := kernel.ι (R.π X)
      comm₂₃ := by simp [step] }
  have : Mono α.τ₃ := inferInstanceAs (Mono (kernel.ι (R.π X)))
  rw [← ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  exact R.step_exact _

variable (X : Subtype W)

def cycles : ℕ → Subtype W
  | 0 => X
  | n+1 => R.next (cycles n)

abbrev terms (n : ℕ) := R.cover (R.cycles X n)

def d (n : ℕ) : R.terms X (n+1) ⟶ R.terms X n := R.step (R.cycles X n)

def chain : ChainComplex C ℕ :=
  ChainComplex.of (R.terms X) (R.d X) (fun n => R.step_step (R.cycles X n))

lemma d_eq (n : ℕ) : (R.chain X).d (n+1) n = R.d X n :=
  ChainComplex.of_d (R.terms X) (R.d X) n

lemma exact_at (n : ℕ) : (R.chain X).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', d_eq]
  exact R.two_exact (R.cycles X n)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def resolution : ProjectiveResolution X.val where
  complex := R.chain X
  projective n := R.proj (R.cycles X n)
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨R.π X, by
    rw [R.d_eq X 0]
    exact R.step_π X⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨R.step_exact X, R.surj X⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [d_eq, d, cycles]) (by simp)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact R.exact_at X n
      · apply ChainComplex.exactAt_succ_single_obj⟩

variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasProjectiveResolutions C] (F : C ⥤ D) [F.Additive]

include R in
theorem vanishes (pres : ∀ E : ShortComplex C, W E.X₃ → E.Exact → (E.map F).Exact)
    (n : ℕ) : IsZero ((F.leftDerived (n+1)).obj X.val) := by
  let P := R.resolution X
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj F (n+1))
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
  apply pres ((R.chain X).sc' (n+2) (n+1) n)
  · exact R.cover_mem (R.cycles X n)
  · exact (HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n
      (by simp) (by simp)).mp (R.exact_at X n)

end System
end Han.Resolving
