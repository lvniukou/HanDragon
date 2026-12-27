import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! Iterating a split triangle. All sums, shifts and homology objects in
this file belong to the categories themselves. No quotient of a category
by isomorphism and no infinite coproduct are needed. -/
open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace Han.Tower
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts
universe u v u' v'
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasBinaryBiproducts D]
  [HasShift D ℤ]

def iter (T : D ⥤ D) (X : D) : ℕ → D
  | 0 => X
  | n+1 => T.obj (iter T X n)

variable (T : D ⥤ D) [T.Additive] [T.CommShift ℤ] {X Y : D}
variable (e : Y ≅ X ⊞ ((T.obj Y)⟦(1 : ℤ)⟧))

/-- Apply the same functor repeatedly to a single splitting. -/
def row : ∀ n : ℕ, iter T Y n ≅ iter T X n ⊞ ((iter T Y (n+1))⟦(1 : ℤ)⟧)
  | 0 => e
  | n+1 => T.mapIso (row n) ≪≫ T.mapBiprod _ _ ≪≫
      biprod.mapIso (Iso.refl _) ((T.commShiftIso (1 : ℤ)).app (iter T Y (n+1)))

variable {C : Type u'} [Category.{v'} C] [Abelian C]
variable (H : ℤ → D ⥤ C) [∀ i, (H i).Additive]
  (shift : ∀ (V : D) (i : ℤ), (H i).obj (V⟦(1 : ℤ)⟧) ≅ (H (i+1)).obj V)

def graded (n : ℕ) (i : ℤ) :
    (H i).obj (iter T Y n) ≅
      (H i).obj (iter T X n) ⊞ (H (i+1)).obj (iter T Y (n+1)) :=
  (H i).mapIso (row T e n) ≪≫ (H i).mapBiprod _ _ ≪≫
    biprod.mapIso (Iso.refl _) (shift _ _)

include e shift in
theorem zero_iff (n : ℕ) (i : ℤ) :
    IsZero ((H i).obj (iter T Y n)) ↔
      IsZero ((H i).obj (iter T X n)) ∧ IsZero ((H (i+1)).obj (iter T Y (n+1))) :=
  (graded T e H shift n i).isZero_iff.trans (biprod_isZero_iff _ _)

include e shift in
/-- One nonzero class in the n-th power forces a class n degrees further
down in the derived quotient. -/
theorem descend (n : ℕ) (i : ℤ)
    (h : ¬ IsZero ((H i).obj (iter T X n))) :
    ¬ IsZero ((H (i - n)).obj Y) := by
  suffices aux : ∀ b t : ℕ, b + t = n → ¬ IsZero ((H (i - t)).obj (iter T Y b)) by
    exact aux 0 n (zero_add _)
  intro b t
  induction t generalizing b with
  | zero =>
    intro heq hz
    simp only [Nat.add_zero] at heq
    subst b
    simp only [Nat.cast_zero, sub_zero] at hz
    exact h ((zero_iff T e H shift n i).mp hz).1
  | succ t ih =>
    intro heq hz
    have z := ((zero_iff T e H shift b (i - (↑(t+1 : ℕ) : ℤ))).mp hz).2
    rw [show i - (↑(t+1 : ℕ) : ℤ) + 1 = i - t by omega] at z
    exact ih (b+1) (by omega) z

include e shift in
/-- In degree zero the last summand is in cohomological degree one;
this is the only place the connectivity of the trace of the tower enters. -/
theorem trace_zero
    (top : ∀ n : ℕ, IsZero ((H 1).obj (iter T Y (n+1))))
    (base : ∀ d : ℕ, 0 < d → IsZero ((H (-(d : ℤ))).obj X))
    (powers : ∀ n d : ℕ, IsZero ((H (-(d : ℤ))).obj (iter T X (n+1))))
    (n d : ℕ) (pos : 0 < n + d) : IsZero ((H (-(d : ℤ))).obj (iter T Y n)) := by
  induction d generalizing n with
  | zero =>
    apply (zero_iff T e H shift n _).mpr
    constructor
    · cases n with
      | zero => omega
      | succ n => exact powers n 0
    · simpa using top n
  | succ d ih =>
    apply (zero_iff T e H shift n _).mpr
    constructor
    · cases n with
      | zero => exact base _ (by omega)
      | succ n => exact powers n (d+1)
    · rw [show -(↑(d+1 : ℕ) : ℤ) + 1 = -d by omega]
      exact ih (n+1) (by omega)

end Han.Tower
