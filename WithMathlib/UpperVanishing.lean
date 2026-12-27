import WithMathlib.Triangular
import WithMathlib.Resolving
import WithMathlib.LineRank

/-! Direct calculation of positive Hochschild homology by resolutions
whose terms remain supported in the upper triangular region. -/

open CategoryTheory Han.Hochschild Han.Resolving
namespace Han.Triangular

universe u v
variable {I : Type v} {k A : Type u} [Field k] [Ring A] [Algebra k A]
    {e : I → A} {rank : I → ℕ}

/-- It suffices to find projective presentations with the given support
and to preserve exactness on complexes with upper triangular right term. -/
theorem vanish_of_up (hb : Quiver.Ranked e rank)
    (covers : ∀ X : ModuleCat.{u} (Env k A), Up k e rank X →
      ∃ (P : ModuleCat.{u} (Env k A)) (f : P ⟶ X), Projective P ∧ Epi f ∧ Up k e rank P)
    (pres : ∀ (X Y Z : ModuleCat.{u} (Env k A)) (f : X ⟶ Y) (g : Y ⟶ Z),
      Up k e rank Z → Function.Exact f g →
        Function.Exact ((coinvariants k A).map f) ((coinvariants k A).map g))
    (n : ℕ) (hn : 0 < n) : Subsingleton (HH k A n) := by
  let R : System (Up k e rank) := ⟨fun f _ => up_of_mono f, covers⟩
  let X : Subtype (Up k e rank) := ⟨diagonal k A, diagonal_up k hb⟩
  cases n with
  | zero => omega
  | succ n =>
    apply ModuleCat.isZero_iff_subsingleton.mp
    apply R.vanishes X (coinvariants k A) _ n
    intro E hE h
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      (pres _ _ _ E.f E.g hE
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact E).mp h))

end Han.Triangular
