import Mathlib

def wishpool_target_prop : Prop :=
  let count : ℕ → ℤ := fun width =>
    (Nat.card {A : Fin 7 × Fin width → Fin 6 //
      (∃ j : Fin width, j.val = 0 ∧ A (0, j) = 0) ∧
      (∀ (j : Fin width) (h : j.val + 1 < width) (r s : Fin 7),
        (r = s ∨ r.val = s.val + 1) →
          A (r, j) ≠ A (s, ⟨j.val + 1, h⟩) ∧
          (A (r, j)).val + (A (s, ⟨j.val + 1, h⟩)).val ≠ 5) ∧
      (∀ p : Fin 7 × Fin width,
        ((A p = 2 ∨ A p = 3 ∨ A p = 4) →
          ∃ q : Fin 7 × Fin width,
            q.1.val * width + q.2.val < p.1.val * width + p.2.val ∧ A q = 1) ∧
        (A p = 3 →
          ∃ q : Fin 7 × Fin width,
            q.1.val * width + q.2.val < p.1.val * width + p.2.val ∧ A q = 2))} : ℤ)
  ∃ coefficients : Fin 28 → ℤ,
    coefficients 27 ≠ 0 ∧
    ∀ width : ℕ, 35 ≤ width →
      count width = Finset.univ.sum (fun i : Fin 28 =>
        coefficients i * count (width - (i.val + 1)))
