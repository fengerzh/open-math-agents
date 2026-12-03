import Mathlib

/-!
# Geometry of level sets of a convex function

Source: https://mathoverflow.net/questions/277532
Credit: @fengerzh

Let `Ω ⊂ ℝⁿ` be open and `f : Ω → ℝ` such that for some real `l` the function
`x ↦ f x + l * ‖x‖²` is convex. Assume, in the source's explicit form, that
every supporting hyperplane of `x ↦ f x + l * ‖x‖²` at a point `x` is *not
parallel* to the supporting functional of `x ↦ l * ‖x‖²` at the same point `x`
(whose linear part is a scalar multiple of `y ↦ ⟪x, y⟫`; in particular zero
supporting functionals are excluded).

Question: is it true that each nonempty level set `f⁻¹(c)` has Hausdorff
dimension `n - 1`, and that its `(n - 1)`-dimensional Hausdorff measure is
locally finite?

Faithfulness notes:
* The nonempty guard gives the statement content: the Hausdorff dimension of
  `∅` is `0`, and the question is about level sets of values actually taken
  by `f` (the source's convex-case justification also argues on nonempty
  boundaries).
* `l` is part of the data: the statement quantifies over every `(f, l)` pair
  satisfying the two hypotheses, matching the source's "for some λ, ... [and
  assume the slope condition for that same λ]".
* "Locally finite Hausdorff measure" is formalized as: every point of `ℝⁿ` has
  a ball meeting the level set in finite `(n - 1)`-dimensional Hausdorff
  measure.
-/

namespace OMA.S_mo_277532

open MeasureTheory
open scoped Classical
open scoped ENNReal

/-- The ambient space `ℝⁿ`. -/
abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The function `x ↦ f x + l * ‖x‖²`, lifted to the ambient space (it equals
the source's function on `Ω`; the value off `Ω` is never used). -/
noncomputable def semiconvex {n : ℕ} (Ω : Set (En n)) (f : ↥Ω → ℝ) (l : ℝ) :
    En n → ℝ := fun x => if hx : x ∈ Ω then f ⟨x, hx⟩ + l * ‖x‖ ^ 2 else 0

/-- The continuous linear functional `a` supports the graph of
`x ↦ f x + l * ‖x‖²` over `Ω` at `x`: the affine hyperplane with linear part
`a` through the graph point `(x, f x + l * ‖x‖²)` lies below the graph over
`Ω`. -/
def SupportsAt {n : ℕ} (Ω : Set (En n)) (f : ↥Ω → ℝ) (l : ℝ) (x : En n)
    (a : En n →L[ℝ] ℝ) : Prop :=
  x ∈ Ω ∧ ∀ y ∈ Ω, semiconvex Ω f l y ≥ semiconvex Ω f l x + a (y - x)

/-- The source's explicit nondegeneracy hypothesis: every supporting functional
of `x ↦ f x + l * ‖x‖²` at `x` is not parallel to the supporting functional of
`x ↦ l * ‖x‖²` at `x`, i.e. is not a scalar multiple of `y ↦ ⟪x, y⟫`. -/
def SlopeCondition {n : ℕ} (Ω : Set (En n)) (f : ↥Ω → ℝ) (l : ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ a : En n →L[ℝ] ℝ, SupportsAt Ω f l x a → ¬∃ t : ℝ, a = t • (innerSL ℝ x)

/-- The level set of `f` at level `c`, viewed as a subset of the ambient space. -/
def levelSet {n : ℕ} (Ω : Set (En n)) (f : ↥Ω → ℝ) (c : ℝ) : Set (En n) :=
  {x | ∃ hx : x ∈ Ω, f ⟨x, hx⟩ = c}

/-- The question: each nonempty level set of `f` has Hausdorff dimension
`n - 1`, and its `(n - 1)`-dimensional Hausdorff measure is locally finite. -/
theorem main :
    ∀ (n : ℕ) (Ω : Set (En n)) (f : ↥Ω → ℝ) (l : ℝ),
      IsOpen Ω →
      ConvexOn ℝ Ω (semiconvex Ω f l) →
      SlopeCondition Ω f l →
      ∀ c : ℝ, (levelSet Ω f c).Nonempty →
        dimH (levelSet Ω f c) = ((n - 1 : ℕ) : ENNReal) ∧
        ∀ x : En n, ∃ r : ℝ, 0 < r ∧
          MeasureTheory.Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)
              (levelSet Ω f c ∩ Metric.ball x r) < ∞ := by
  sorry

end OMA.S_mo_277532
