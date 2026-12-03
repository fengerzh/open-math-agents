import Mathlib

/-!
# Planar arc on a topologically embedded sphere or disk in ℝ³

Source: https://mathoverflow.net/questions/322332
Credit: @fengerzh

An arc is a set homeomorphic to the unit interval `[0, 1]`; an arc in `ℝ³` is
planar if it is contained in some plane.

Question 1. Does every topologically embedded sphere in `ℝ³` necessarily contain
a planar arc?

Question 2. Does every topologically embedded disk in `ℝ³` necessarily contain a
planar arc?

Posed by Wlodek Kuperberg. `main` is the conjunction of the two questions, each
read as its affirmative assertion; a disproof exhibits a counterexample, as the
source intends.
-/

namespace OMA.S_mo_322332

/-- The ambient space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `IsArc a`: the set `a` is an arc, i.e. homeomorphic to the unit interval
`[0, 1]`. -/
def IsArc (a : Set E3) : Prop :=
  Nonempty (↥(Set.Icc (0 : ℝ) 1) ≃ₜ ↥a)

/-- `LiesInPlane a`: the set `a` is contained in some affine plane of `ℝ³`,
i.e. in a level set `{x | φ x = c}` of some nonzero continuous linear
functional `φ`. -/
def LiesInPlane (a : Set E3) : Prop :=
  ∃ φ : E3 →L[ℝ] ℝ, φ ≠ 0 ∧ ∃ c : ℝ, ∀ x ∈ a, φ x = c

/-- `IsPlanarArc a`: the set `a` is a planar arc in `ℝ³`. -/
def IsPlanarArc (a : Set E3) : Prop :=
  IsArc a ∧ LiesInPlane a

/-- `IsTopologicalSphere S`: the set `S ⊆ ℝ³` is a topologically embedded
sphere, i.e. homeomorphic to the unit 2-sphere. -/
def IsTopologicalSphere (S : Set E3) : Prop :=
  Nonempty (↥(Metric.sphere (0 : E3) 1) ≃ₜ ↥S)

/-- `IsTopologicalDisk D`: the set `D ⊆ ℝ³` is a topologically embedded disk,
i.e. homeomorphic to the closed unit disk in `ℝ²`. -/
def IsTopologicalDisk (D : Set E3) : Prop :=
  Nonempty (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ ↥D)

/-- **Question 1 ∧ Question 2**: every topologically embedded sphere in `ℝ³`
contains a planar arc, and every topologically embedded disk in `ℝ³` contains a
planar arc. -/
theorem main :
    (∀ S : Set E3, IsTopologicalSphere S → ∃ a : Set E3, a ⊆ S ∧ IsPlanarArc a) ∧
      (∀ D : Set E3, IsTopologicalDisk D → ∃ a : Set E3, a ⊆ D ∧ IsPlanarArc a) := by
  sorry

end OMA.S_mo_322332
