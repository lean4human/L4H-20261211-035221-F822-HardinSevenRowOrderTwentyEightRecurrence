import Mathlib

namespace Hardin
open Finset
def coeff : Fin 28 → ℤ :=
  ![56,-1121,10031,-28743,-205763,2246260,-8872005,14232587,13274202,
    -100057499,160284719,-15545276,-288148821,358764712,-15842174,
    -317809548,241138948,33438832,-129718932,51028928,14980704,
    -17336896,3733008,966720,-659392,139520,-13568,512]
def answer (i : Fin 28) := coeff i * 128^(i.val+1)
theorem last : answer 27 ≠ 0 := by decide +kernel
theorem unitSum : ∑ i, coeff i = 1 := by
  simp [Fin.sum_univ_succ,coeff]
theorem propagate {V : Type} [AddCommGroup V] (A : V →+ V)
    (v : ℕ → V) (step : ∀ k, 1 ≤ k → v (k+1) = A (v k))
    (base : v 35 = ∑ i : Fin 28, coeff i • v (35-(i.val+1))) :
    ∀ k, 35 ≤ k → v k = ∑ i : Fin 28, coeff i • v (k-(i.val+1)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact base
  | succ k hk ih =>
    rw [step k (by omega),ih,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_zsmul,show k+1-(i.val+1)=k-(i.val+1)+1 by omega,step _ (by omega)]
theorem liftCount {V : Type} [AddCommGroup V] (A : V →+ V)
    (v : ℕ → V) (step : ∀ k, 1 ≤ k → v (k+1) = A (v k))
    (base : v 35 = ∑ i : Fin 28, coeff i • v (35-(i.val+1)))
    (L : V →+ ℤ) (a : ℕ → ℤ)
    (eqn : ∀ k, 2 ≤ k → 48*a k = 128^k*(L (v k)+6))
    (k : ℕ) (hk : 35 ≤ k) :
    a k = ∑ i : Fin 28, answer i * a (k-(i.val+1)) := by
  apply mul_left_cancel₀ (by decide : (48:ℤ) ≠ 0)
  rw [eqn k (by omega),propagate A v step base k hk,map_sum]
  calc
    _ = 128^k * ∑ i : Fin 28, (coeff i * L (v (k-(i.val+1))) + coeff i*6) := by
      rw [sum_add_distrib,← sum_mul,unitSum,one_mul]
      simp only [map_zsmul,smul_eq_mul]
    _ = _ := by
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm (48:ℤ),eqn _ (by omega),answer,← mul_add]
      have hp : (128:ℤ)^k = 128^(i.val+1)*128^(k-(i.val+1)) := by
        rw [← pow_add,Nat.add_sub_of_le (by omega)]
      rw [hp]
      ring
def terms : List ℤ := List.ofFn coeff
def residual {V : Type} [AddCommGroup V] (A : V →+ V) (v : V) :=
  terms.foldl (fun x c => A x - c • v) v
lemma residual_eq {V : Type} [AddCommGroup V] (A : V →+ V) (v : ℕ → V)
    (hv : ∀ n, 1 ≤ n → v (n+1)=A (v n)) (n : ℕ) (hn : 1 ≤ n)
    {l : ℕ} (f : Fin l → ℤ) :
    (List.ofFn f).foldl (fun x c => A x - c • v n) (v n) =
      v (n+l) - ∑ i : Fin l, f i • v (n+l-(i.val+1)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,map_sub,map_sum,map_zsmul]
    rw [Fin.sum_univ_castSucc,Nat.add_succ,hv (n+l) (by omega),← sub_sub]
    simp only [Fin.val_last,Fin.val_castSucc]
    have e : n+l+1-(l+1)=n := by omega
    rw [e]
    congr 2
    apply sum_congr rfl
    intro i _
    rw [show n+l+1-(i.val+1)=n+l-(i.val+1)+1 by omega,hv _ (by omega)]
theorem fromZero {V : Type} [AddCommGroup V] (A : V →+ V) (v : ℕ → V)
    (hv : ∀ n, 1 ≤ n → v (n+1)=A (v n)) (zero : residual A (v 7)=0) :
    v 35 = ∑ i : Fin 28, coeff i • v (35-(i.val+1)) := by
  unfold residual terms at zero
  rw [residual_eq A v hv 7 (by decide),sub_eq_zero] at zero
  exact zero
def options (x : ℕ) : List ℕ := if x = 0 then [1,2] else [3-x]
def links : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => [(1,0),(2,0)]
  | d+1, x => (options (x%3)).flatMap fun t =>
      (links d (x/3)).map fun p => (t, (x%3+p.1+3-t)%3+3*p.2)
inductive Tree where
  | leaf : ℤ → Tree
  | fork : Tree → Tree → Tree → Tree
def Tree.atIndex : Tree → ℕ → ℤ
  | .leaf x, _ => x
  | .fork a b c, i =>
    if i%3=0 then a.atIndex (i/3) else if i%3=1 then b.atIndex (i/3) else c.atIndex (i/3)
def grow : ℕ → (ℕ → ℤ) → Tree
  | 0, f => .leaf (f 0)
  | n+1, f => .fork (grow n (fun i => f (3*i))) (grow n (fun i => f (3*i+1)))
      (grow n (fun i => f (3*i+2)))
lemma grow_spec (n : ℕ) (f : ℕ → ℤ) (i : ℕ) (hi : i < 3^n) :
    (grow n f).atIndex i = f i := by
  induction n generalizing f i with
  | zero =>
    have : i=0 := by simpa using hi
    subst i; rfl
  | succ n ih =>
    rw [pow_succ] at hi
    rw [grow,Tree.atIndex]
    split_ifs <;> rw [ih _ _ (by omega)] <;> congr 1 <;> omega
def Tree.vanish : Tree → Bool
  | .leaf x => x == 0
  | .fork a b c => a.vanish && b.vanish && c.vanish
lemma Tree.vanish_spec (t : Tree) (h : t.vanish=true) (i : ℕ) : t.atIndex i=0 := by
  induction t generalizing i with
  | leaf x => simpa [vanish,atIndex] using h
  | fork a b c ha hb hc =>
    simp [vanish] at h
    rw [atIndex]
    split_ifs
    · exact ha h.1.1 _
    · exact hb h.1.2 _
    · exact hc h.2 _
def jump (d i : ℕ) (t : Tree) : ℤ :=
  ((links d i).map fun p => t.atIndex p.2).sum
def initTree (d : ℕ) := (List.range 6).foldl
  (fun t _ => grow d fun i => jump d i t) (.leaf 1 : Tree)
def testTree (d : ℕ) (cs : List ℤ) : Bool :=
  let t := initTree d
  let u := cs.foldl (fun x c => grow d fun i => jump d i x - c*t.atIndex i) t
  u.vanish
end Hardin
