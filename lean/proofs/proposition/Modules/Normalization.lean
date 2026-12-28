import Colorings
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinGraphNormalization

namespace Hardin
open SimpleGraph D5.S3.Combinatorics.TraceAvoidingArrays
open HardinGraphNormalization
variable {k : ℕ}
def idx (hk : 2 ≤ k) : Cell k ≃ Fin (7*k-1+1) :=
  finProdFinEquiv.trans (finCongr (by omega))
lemma pos (hk : 2 ≤ k) (p : Cell k) : (idx hk p).val = p.1.val*k+p.2.val := by
  change (finProdFinEquiv p).val = _
  rw [finProdFinEquiv_apply_val, Nat.mul_comm,Nat.add_comm]
def line (hk : 2 ≤ k) := (grid k).comap (idx hk).symm
def back (hk : 2 ≤ k) : line hk ≃g grid k where
  toEquiv := (idx hk).symm
  map_rel_iff' := Iff.rfl
lemma normCount (hk : 2 ≤ k) :
    48*(Nat.card (Legal (line hk)) : ℤ) =
      128^k*((Nat.card ((grid k).Coloring (Fin 3)) : ℤ)+6) := by
  have he : ∃ u v, (line hk).Adj u v := by
    let a : Cell k := (0,⟨0,by omega⟩)
    let b : Cell k := (0,⟨1,by omega⟩)
    refine ⟨idx hk a,idx hk b,?_⟩
    change (grid k).Adj ((idx hk).symm _) ((idx hk).symm _)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact Or.inl ⟨rfl,Or.inl rfl⟩
  have h := (connected_count (line hk) ((back hk).preconnected_iff.mpr (connected k hk))
    ((colorable_congr (back hk)).mpr (bipartite k)) he).2.2
  rw [Nat.card_congr (coloringCongr (back hk) (Equiv.refl (Fin 3))),
      show 7*k-1+1 = 7*k by omega,pow_mul] at h
  rw [show (2:ℕ)^7=128 by decide] at h
  exact_mod_cast h
open D5.S3.Combinatorics.TraceAvoidingArrays HardinGraphNormalization
def Literal (width : ℕ) :=
  {A : Fin 7 × Fin width → Fin 6 //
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
            q.1.val * width + q.2.val < p.1.val * width + p.2.val ∧ A q = 2))}

lemma equivCond (hk : 2 ≤ k) (A : Cell k → Fin 6) :
    (∃ j : Fin k, j.val = 0 ∧ A (0,j) = 0) ↔ (A ∘ (idx hk).symm) 0 = 0 := by
  let j : Fin k := ⟨0,by omega⟩
  have he : idx hk (0,j) = 0 := by
    apply Fin.ext
    simp [pos,j]
  rw [Function.comp_apply,← he,Equiv.symm_apply_apply]
  constructor
  · rintro ⟨i,hi,h⟩
    rwa [show j = i from Fin.ext hi.symm]
  · exact fun h => ⟨j,rfl,h⟩
def litEquiv (hk : 2 ≤ k) : Literal k ≃ Legal (line hk) := by
  refine Equiv.subtypeEquiv ((idx hk).arrowCongr (Equiv.refl (Fin 6))) ?_
  intro A
  simp only [HardinGraphNormalization.Normal, HardinA233175PairStrip.good_iff, Bool.false_eq_true,false_or,
    Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
  rw [equivCond hk]
  simp only [← (idx hk).forall_congr_right, ← (idx hk).exists_congr_right,
    Equiv.symm_apply_apply,Fin.lt_def,pos,line,SimpleGraph.comap_adj]
  constructor
  · rintro ⟨h0,h,hord⟩
    refine ⟨⟨h0,hord⟩,?_⟩
    have hf (p q : Cell k) (hp : fwd p q) :
        A p ≠ A q ∧ (A p).val + (A q).val ≠ 5 := by
      rcases p with ⟨r,j⟩
      rcases q with ⟨s,l⟩
      obtain ⟨he,hr⟩ := hp
      have hj : j.val+1 < k := he.symm ▸ l.isLt
      rw [show l = ⟨j.val+1,hj⟩ from Fin.ext he.symm]
      exact h j hj r s hr
    intro p q hp
    rcases hp with hp|hp
    · exact hf p q hp
    · obtain ⟨hne,hs⟩ := hf q p hp
      exact ⟨hne.symm,by rwa [Nat.add_comm]⟩
  · rintro ⟨⟨h0,hord⟩,h⟩
    refine ⟨h0,?_,hord⟩
    intro j hj r s hr
    exact h (r,j) (s,⟨j.val+1,hj⟩) (Or.inl ⟨rfl,hr⟩)
end Hardin
