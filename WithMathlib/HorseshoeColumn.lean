import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Splicing short exact sequences into a projective resolution

The differentials pass through the common object of two adjacent
short exact sequences. A family of commutative squares induces an
augmentation-preserving chain map.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
noncomputable section
namespace Han.Horseshoe

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The short exact sequences Z(n+1) → X(n) → Z(n) in one column. -/
structure Column (C : Type u) [Category.{v} C] [Abelian C] where
  X : ℕ → C
  Z : ℕ → C
  p : ∀ n, X n ⟶ Z n
  j : ∀ n, Z (n + 1) ⟶ X n
  w : ∀ n, j n ≫ p n = 0
  shortExact : ∀ n, (ShortComplex.mk _ _ (w n)).ShortExact
  projective : ∀ n, Projective (X n)

namespace Column

variable (A : Column C)

def d (n : ℕ) : A.X (n + 1) ⟶ A.X n := A.p (n + 1) ≫ A.j n

@[reassoc (attr := simp)]
lemma d_p (n : ℕ) : A.d n ≫ A.p n = 0 := by rw [d, assoc, A.w, comp_zero]

lemma d_d (n : ℕ) : A.d (n + 1) ≫ A.d n = 0 := by
  change A.d (n + 1) ≫ A.p (n + 1) ≫ A.j n = 0
  rw [← assoc, A.d_p, zero_comp]

lemma exact_d_p (n : ℕ) : (ShortComplex.mk _ _ (A.d_p n)).Exact := by
  let φ : ShortComplex.mk _ _ (A.d_p n) ⟶ ShortComplex.mk _ _ (A.w n) :=
    { τ₁ := A.p (n + 1)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := (comp_id _).symm }
  have : Epi φ.τ₁ := (A.shortExact (n + 1)).epi_g
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr (A.shortExact n).exact

lemma exact_d_d (n : ℕ) : (ShortComplex.mk _ _ (A.d_d n)).Exact := by
  let φ : ShortComplex.mk _ _ (A.d_p (n + 1)) ⟶ ShortComplex.mk _ _ (A.d_d n) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := A.j n
      comm₂₃ := id_comp _ }
  have : Mono φ.τ₃ := (A.shortExact n).mono_f
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp (A.exact_d_p (n + 1))

abbrev complex : ChainComplex C ℕ := ChainComplex.of A.X A.d A.d_d

@[simp]
lemma complex_d (n : ℕ) : A.complex.d (n + 1) n = A.d n :=
  ChainComplex.of_d _ _ _

lemma exactAt_succ (n : ℕ) : A.complex.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', ChainComplex.of_d]
  exact A.exact_d_d n

/-- The augmentation is the epimorphism at the bottom of the column. -/
def augmentation : A.complex ⟶ (ChainComplex.single₀ C).obj (A.Z 0) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨A.p 0, by rw [A.complex_d 0, A.d_p]⟩

@[simp]
lemma augmentation_zero : A.augmentation.f 0 = A.p 0 :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma quasiIso : QuasiIso A.augmentation := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · dsimp
      refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
        ⟨A.exact_d_p 0, (A.shortExact 0).epi_g⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp; exact (A.complex_d 0).symm) (by simp)
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · exact A.exactAt_succ n
    · apply ChainComplex.exactAt_succ_single_obj

def resolution : ProjectiveResolution (A.Z 0) where
  complex := A.complex
  projective := A.projective
  π := A.augmentation
  quasiIso := A.quasiIso

variable (B : Column C) (x : ∀ n, A.X n ⟶ B.X n) (z : ∀ n, A.Z n ⟶ B.Z n)
  (hp : ∀ n, x n ≫ B.p n = A.p n ≫ z n)
  (hj : ∀ n, z (n + 1) ≫ B.j n = A.j n ≫ x n)

/-- A morphism of the short exact sequences respects the spliced differentials. -/
def map (x : ∀ n, A.X n ⟶ B.X n) (z : ∀ n, A.Z n ⟶ B.Z n)
    (hp : ∀ n, x n ≫ B.p n = A.p n ≫ z n)
    (hj : ∀ n, z (n + 1) ≫ B.j n = A.j n ≫ x n) : A.complex ⟶ B.complex :=
  ChainComplex.ofHom x (by
    intro n
    rw [A.complex_d, B.complex_d, d, d, reassoc_of% (hp (n + 1)), hj, assoc])

lemma map_augmentation :
    A.map B x z hp hj ≫ B.augmentation =
      A.augmentation ≫ (ChainComplex.single₀ C).map (z 0) := by
  apply (ChainComplex.toSingle₀Equiv _ _).injective
  apply Subtype.ext
  change x 0 ≫ B.augmentation.f 0 = A.augmentation.f 0 ≫
    ((ChainComplex.single₀ C).map (z 0)).f 0
  rw [B.augmentation_zero, A.augmentation_zero, ChainComplex.single₀_map_f_zero]
  exact hp 0

end Column
end Han.Horseshoe
