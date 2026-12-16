import Mathlib

/-!
Check the change of coordinates in Guillabert and Camelo, Lemma 3.3.

For two bilinear central extension laws over F₂, a pair of linear changes of
coordinates preserving the square maps lifts to a multiplicative bijection.
The central coordinate needs a correction whose polarization is the difference
of the two bilinear laws. This file proves that assertion for all dimensions.
-/

namespace Erdos1160Review

abbrev Vec (d : ℕ) := Fin d → ZMod 2

/-- The multiplication in coordinates from Lemma 2.7. -/
def law {V W : Type} [Add V] [Add W] (B : V → V → W) (x y : V × W) : V × W :=
  (x.1 + y.1, x.2 + y.2 + B x.1 y.1)

section Counterexample

private abbrev Plane := ZMod 2 × ZMod 2
private def cross (x y : Plane) := x.1 * y.2
private def naive (p : Plane × ZMod 2) : Plane × ZMod 2 := (p.1.swap, p.2)

theorem swap_preserves_diagonal (x : Plane) : cross x.swap x.swap = cross x x :=
  mul_comm x.2 x.1

theorem swap_fails_to_multiply :
    let x : Plane × ZMod 2 := ((1, 0), 0)
    let y : Plane × ZMod 2 := ((0, 1), 0)
    naive (law cross x y) ≠ law cross (naive x) (naive y) := by
  decide

end Counterexample

variable {d : ℕ} {W : Type} [AddCommGroup W]

/-- In characteristic two an alternating bilinear map has a quadratic refinement.
Add one coordinate at a time, adding all its cross terms with earlier coordinates. -/
theorem refinement [Module (ZMod 2) W] (D : Vec d → Vec d → W)
    (left : ∀ x y z, D (x + y) z = D x z + D y z)
    (right : ∀ x y z, D x (y + z) = D x y + D x z)
    (alt : ∀ x, D x x = 0) :
    ∃ q : Vec d → W, ∀ x y, q (x + y) = q x + q y + D x y := by
  have symm (x y) : D x y = D y x := by
    have e := alt (x + y)
    rw [left, right, right, alt, alt, zero_add, add_zero] at e
    exact add_left_cancel ((ZModModule.add_self (D x y)).trans e.symm)
  have zleft (x) : D 0 x = 0 := by
    have e := left 0 0 x
    rw [zero_add] at e
    exact add_eq_left.mp e.symm
  have zright (x) : D x 0 = 0 := (symm x 0).trans (zleft x)
  let axis (i : Fin d) (x : Vec d) : Vec d := Pi.single i (x i)
  let part (s : Finset (Fin d)) (x : Vec d) := ∑ i ∈ s, axis i x
  have axis_add (i) (x y : Vec d) : axis i (x + y) = axis i x + axis i y :=
    Pi.single_add (f := fun _ : Fin d => ZMod 2) i (x i) (y i)
  have part_add (s) (x y : Vec d) : part s (x + y) = part s x + part s y := by
    simp only [part, axis_add, Finset.sum_add_distrib]
  have same (i) (x y : Vec d) : D (axis i x) (axis i y) = 0 := by
    have cases₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases cases₂ (x i) with hx | hx <;> rcases cases₂ (y i) with hy | hy <;>
      simp only [axis, hx, hy, Pi.single_zero, zleft, zright, alt]
  have aux (s : Finset (Fin d)) :
      ∃ q : Vec d → W, ∀ x y, q (x + y) = q x + q y + D (part s x) (part s y) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, fun x y => by simp [part, alt]⟩
    | @insert i s hi ih =>
      obtain ⟨q, hq⟩ := ih
      have ins (x) : part (insert i s) x = axis i x + part s x :=
        Finset.sum_insert hi
      refine ⟨fun x => q x + D (axis i x) (part s x), ?_⟩
      intro x y
      simp only [hq, ins, axis_add, part_add, left, right, same, zero_add]
      rw [symm (axis i y) (part s x)]
      abel
  have full (x : Vec d) : part Finset.univ x = x :=
    Finset.univ_sum_single (M := fun _ : Fin d => ZMod 2) x
  simpa only [full] using aux Finset.univ

/-- A change preserving the square map has a multiplicative lift, even when the
uncorrected map fails. Both central extensions use the law in Lemma 2.7. -/
theorem corrected_lift {W' : Type} [AddCommGroup W'] [Module (ZMod 2) W']
    (B : Vec d → Vec d → W) (B' : Vec d → Vec d → W')
    (l : ∀ x y z, B (x + y) z = B x z + B y z)
    (r : ∀ x y z, B x (y + z) = B x y + B x z)
    (l' : ∀ x y z, B' (x + y) z = B' x z + B' y z)
    (r' : ∀ x y z, B' x (y + z) = B' x y + B' x z)
    (α : Vec d ≃+ Vec d) (ψ : W ≃+ W')
    (diag : ∀ x, B' (α x) (α x) = ψ (B x x)) :
    ∃ F : Vec d × W ≃ Vec d × W',
      (∀ x y, F (law B x y) = law B' (F x) (F y)) ∧
      (∀ x w, (F (x, w)).1 = α x) ∧ (∀ w, (F (0, w)).2 = ψ w) := by
  let D (x y) := B' (α x) (α y) - ψ (B x y)
  have left (x y z) : D (x + y) z = D x z + D y z := by
    simp only [D, map_add, l, l']
    abel
  have right (x y z) : D x (y + z) = D x y + D x z := by
    simp only [D, map_add, r, r']
    abel
  have alt (x) : D x x = 0 := sub_eq_zero.mpr (diag x)
  obtain ⟨q, hq⟩ := refinement D left right alt
  have qzero : q 0 = 0 := by
    have e := hq 0 0
    rw [zero_add, alt, add_zero] at e
    exact add_eq_left.mp e.symm
  let F : Vec d × W ≃ Vec d × W' :=
    { toFun := fun p => (α p.1, ψ p.2 + q p.1)
      invFun := fun p => (α.symm p.1, ψ.symm (p.2 - q (α.symm p.1)))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨F, ?_, fun _ _ => rfl, ?_⟩
  · rintro ⟨x, w⟩ ⟨y, v⟩
    apply Prod.ext
    · exact map_add α x y
    · change ψ (w + v + B x y) + q (x + y) = ψ w + q x + (ψ v + q y) + B' (α x) (α y)
      simp only [map_add, hq, D]
      abel
  · simp [F, qzero]

#print axioms swap_fails_to_multiply
#print axioms corrected_lift

end Erdos1160Review
