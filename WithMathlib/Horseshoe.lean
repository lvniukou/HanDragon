import WithMathlib.HorseshoeData
import WithMathlib.HorseshoeCover
import WithMathlib.HorseshoeColumn

/-!
# Horseshoe lemma

A short exact row has a split projective cover whose kernel is again
short exact. Iterating this construction and projecting to the three
columns gives compatible projective resolutions. No choice of splitting
is required to commute with the differentials.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
noncomputable section
namespace Han

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Horseshoe

variable [EnoughProjectives C]

/-- Take the kernel in the category of short complexes. -/
def next (S : {S : ShortComplex C // S.ShortExact}) :
    {S : ShortComplex C // S.ShortExact} := by
  let t := cover S.val S.property
  have : Epi t.p.τ₁ := t.epi₁
  exact ⟨kernel t.p, kernel_shortExact t.p t.splitting.shortExact S.property⟩

variable (E : ShortComplex C) (h : E.ShortExact)

/-- The successive rows of syzygies, starting with the given row. -/
def rows : ℕ → {S : ShortComplex C // S.ShortExact} :=
  Nat.rec ⟨E, h⟩ (fun _ S => next S)

/-- A split row of projectives in each degree. -/
def terms (n : ℕ) : Cover (rows E h n).val :=
  cover (rows E h n).val (rows E h n).property

def inclusion (n : ℕ) : (rows E h (n + 1)).val ⟶ (terms E h n).T :=
  kernel.ι (terms E h n).p

lemma condition (n : ℕ) : inclusion E h n ≫ (terms E h n).p = 0 :=
  kernel.condition (terms E h n).p

/-- Project the kernel sequences along one of the three evaluation functors. -/
def column (F : ShortComplex C ⥤ C) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
    (proj : ∀ n, Projective (F.obj (terms E h n).T))
    (epi : ∀ n, Epi (F.map (terms E h n).p)) : Column C where
  X n := F.obj (terms E h n).T
  Z n := F.obj (rows E h n).val
  p n := F.map (terms E h n).p
  j n := F.map (inclusion E h n)
  w n := by rw [← F.map_comp, condition, F.map_zero]
  shortExact n := by
    have lim : IsLimit (KernelFork.ofι (inclusion E h n) (condition E h n)) :=
      kernelIsKernel (terms E h n).p
    let l := isLimitForkMapOfIsLimit' F (condition E h n) lim
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ l)
      (mono_of_isLimit_fork l) (epi n)
  projective := proj

/-- Project each column, then use the two squares in each morphism of
short complexes for compatibility with the differentials and augmentation. -/
def data : HorseshoeData E := by
  let A := column E h ShortComplex.π₁ (fun n => (terms E h n).proj₁)
    (fun n => (terms E h n).epi₁)
  let B := column E h ShortComplex.π₂ (fun n => (terms E h n).proj₂)
    (fun n => (terms E h n).epi₂)
  let D := column E h ShortComplex.π₃ (fun n => (terms E h n).proj₃)
    (fun n => (terms E h n).epi₃)
  let f : ∀ n, A.X n ⟶ B.X n := fun n => (terms E h n).T.f
  let g : ∀ n, B.X n ⟶ D.X n := fun n => (terms E h n).T.g
  let u : ∀ n, A.Z n ⟶ B.Z n := fun n => (rows E h n).val.f
  let v : ∀ n, B.Z n ⟶ D.Z n := fun n => (rows E h n).val.g
  have fp : ∀ n, f n ≫ B.p n = A.p n ≫ u n := fun n => (terms E h n).p.comm₁₂.symm
  have gp : ∀ n, g n ≫ D.p n = B.p n ≫ v n := fun n => (terms E h n).p.comm₂₃.symm
  have fj : ∀ n, u (n + 1) ≫ B.j n = A.j n ≫ f n :=
    fun n => (inclusion E h n).comm₁₂.symm
  have gj : ∀ n, v (n + 1) ≫ D.j n = B.j n ≫ g n :=
    fun n => (inclusion E h n).comm₂₃.symm
  exact
    { P := A.resolution
      Q := B.resolution
      R := D.resolution
      f := A.map B f u fp fj
      g := B.map D g v gp gj
      wf := A.map_augmentation B f u fp fj
      wg := B.map_augmentation D g v gp gj
      zero := by
        apply HomologicalComplex.hom_ext
        intro n
        exact (terms E h n).T.zero
      split := fun n => (terms E h n).splitting }

end Horseshoe

/-- The horseshoe lemma for any abelian category admitting projective resolutions. -/
def horseshoe [HasProjectiveResolutions C] (E : ShortComplex C) (h : E.ShortExact) :
    HorseshoeData E := by
  letI : EnoughProjectives C :=
    { presentation X := ⟨{
        p := (projectiveResolution X).complex.X 0
        f := (projectiveResolution X).π.f 0
        epi := inferInstanceAs (Epi ((projectiveResolution X).π.f 0)) }⟩ }
  exact Horseshoe.data E h

end Han
