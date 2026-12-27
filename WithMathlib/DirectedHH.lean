import WithMathlib.TriangularProjective
import WithMathlib.TriangularCoinvariants
import WithMathlib.UpperVanishing

/-! Vanishing of the positive derived Hochschild groups for the actual
directed algebra and for its radical-square-zero line extension. -/
open CategoryTheory Han.Hochschild
namespace Han.Triangular
open Line Encoding
universe u v
variable {I : Type v} [Fintype I] (k : Type u) [Field k]
   {A : Type u} [Ring A] [Algebra k A] {e : I → A} {rank : I → ℕ}

theorem directed_HH (he : CompleteOrthogonalIdempotents e)
    (hb : Quiver.Ranked e rank) (hs : ∀ i (x : A), ∃ t : k, e i * x * e i = t • e i)
    (n : ℕ) (hn : 0 < n) : Subsingleton (HH k A n) :=
  vanish_of_up hb (fun _ hx => projective_epi he hb hx)
    (fun _ _ _ f g hz hex => coinvariants_map_exact he hb hs f g hz hex) n hn

theorem line_HH (d : ℕ) (he : CompleteOrthogonalIdempotents e)
    (hb : Quiver.Ranked e rank) (bound : ∀ i, rank i < 4)
    (hs : ∀ i (x : A), ∃ t : k, e i * x * e i = t • e i)
    (n : ℕ) (hn : 0 < n) : Subsingleton (HH k (S A d) n) :=
  directed_HH k (Quiver.complete_points (d := d) he)
    (Quiver.line_ranked hb bound) (Quiver.line_scalar k hs) n hn

end Han.Triangular
