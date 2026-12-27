import WithMathlib.Frame
import WithMathlib.Finiteness

/-! An explicit rank on all the points of the line algebra S, and
k-linearity of the one-dimensional corner condition. -/
namespace Han.Quiver
open Line Girth Encoding TrivSqZeroExt
variable {B : Type*} [Ring B] {I : Type*} {e : I → B} {rank : I → ℕ} {d : ℕ}

/-- Moving down a layer raises the first summand by four. -/
def lineRank (rank : I → ℕ) (a : Vertex I d) := 4 * (d - a.2.val) + rank a.1

theorem line_ranked (hb : Ranked e rank) (bound : ∀ i, rank i < 4) :
    Ranked (point (d := d) e) (lineRank rank) := by
  intro a b hne x hx
  have := bound a.1
  unfold lineRank
  rcases old_step hb hne hx with h | h <;> omega

variable (k : Type*) [Field k] [Algebra k B]
theorem line_scalar (hs : ∀ i (b : B), ∃ t : k, e i * b * e i = t • e i)
    (a : Vertex I d) (x : S B d) :
    ∃ t : k, point e a * x * point e a = t • point e a := by
  obtain ⟨t,ht⟩ := hs a.1 (x.fst a.2)
  refine ⟨t, ?_⟩
  rw [point_cut, ht]
  apply TrivSqZeroExt.ext <;> funext j
  · by_cases hj : j = a.2 <;> simp [point, hj]
  · simp [point]

end Han.Quiver
