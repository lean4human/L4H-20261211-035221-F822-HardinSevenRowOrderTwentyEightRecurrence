import Recurrence

namespace Hardin
def dif (a b : Fin 3) : Fin 3 := b-a
lemma compatible (a b c : Fin 3) :
    c ≠ a ∧ c ≠ b ↔ dif a c ≠ 0 ∧ dif a c ≠ dif a b := by
  simp [dif, sub_eq_zero]
lemma nextDiff (a b c d : Fin 3) :
    dif c d = dif a b + dif b d - dif a c := by unfold dif; abel
lemma permissible : ∀ x t : Fin 3, (t ≠ 0 ∧ t ≠ x) ↔
    t.val ∈ (if x.val = 0 then [1,2] else [3-x.val] : List ℕ) := by decide
lemma formula : ∀ a b c d : Fin 3, (dif c d).val =
    ((dif a b).val+(dif b d).val+3-(dif a c).val)%3 := by decide
abbrev Col (n : ℕ) := Fin (n+1) → Fin 3
def tail {n : ℕ} (x : Col (n+1)) : Col n := fun i => x i.succ
def code : {n : ℕ} → Col n → ℕ
  | 0, _ => 0
  | n+1, x => (dif (x 0) (x 1)).val + 3*code (n:=n) (tail x)
lemma code_lt {n : ℕ} (x : Col n) : code x < 3^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have := ih (tail x)
    rw [code,pow_succ]
    omega
def legal {n : ℕ} (x y : Col n) :=
  (∀ i, y i ≠ x i) ∧ (∀ i : Fin n, y i.castSucc ≠ x i.succ)
lemma legal_succ {n : ℕ} (x y : Col (n+1)) :
    legal x y ↔ (y 0 ≠ x 0 ∧ y 0 ≠ x 1) ∧ legal (tail x) (tail y) := by
  simp only [legal,Fin.forall_fin_succ,Fin.castSucc_zero,Fin.succ_zero_eq_one,
    Fin.castSucc_succ,tail]
  tauto
def choices (a b : Fin 3) : List (Fin 3) :=
  (options (dif a b).val).map fun (t : ℕ) => a + (Fin.ofNat 3 t)
lemma choices_spec : ∀ a b : Fin 3, (choices a b).Nodup ∧
    ∀ c, c ∈ choices a b ↔ c ≠ a ∧ c ≠ b := by decide
def nextCols : {n : ℕ} → Col n → List (Col n)
  | 0, x => (choices (x 0) (x 0)).map fun a => fun _ => a
  | n+1, x => (choices (x 0) (x 1)).flatMap fun a =>
      (nextCols (n:=n) (tail x)).map fun y => Fin.cons a y
lemma mem_next {n : ℕ} (x y : Col n) : y ∈ nextCols x ↔ legal x y := by
  induction n with
  | zero =>
    rw [nextCols,List.mem_map]
    simp only [legal,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ((choices_spec _ _).2 _ |>.mp ha).1
    · intro h
      exact ⟨y 0,((choices_spec _ _).2 _).mpr ⟨h,h⟩,funext fun i => by rw [show i=0 by omega]⟩
  | succ n ih =>
    rw [legal_succ,nextCols,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hb⟩
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
      simp at *
      exact ⟨((choices_spec _ _).2 _).mp ha,(ih _ _).mp hz⟩
    · rintro ⟨ha,hb⟩
      exact ⟨y 0,((choices_spec _ _).2 _).mpr ha,List.mem_map.mpr
        ⟨tail y,(ih _ _).mpr hb,by funext i;cases i using Fin.cases <;> simp [tail]⟩⟩
lemma nd_next {n : ℕ} (x : Col n) : (nextCols x).Nodup := by
  induction n with
  | zero =>
    rw [nextCols]
    exact (choices_spec _ _).1.map (fun a b h => congrFun h 0)
  | succ n ih =>
    rw [nextCols,List.nodup_flatMap]
    constructor
    · intro a _
      apply List.Nodup.map _ (ih _)
      intro y z he
      funext i
      simpa using congrFun he i.succ
    · apply List.Pairwise.imp _ (choices_spec _ _).1
      intro a b hab c ha hb
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨z,_,he⟩ := List.mem_map.mp hb
      apply hab
      simpa using congrFun he.symm 0
lemma linkFormula {n : ℕ} (x : Col n) :
    (nextCols x).map (fun y => ((dif (x 0) (y 0)).val,code y)) = links n (code x) := by
  induction n with
  | zero =>
    rw [nextCols,List.map_map,links]
    simp only [Function.comp_def,code]
    exact (show ∀ a : Fin 3, (choices a a).map (fun z => ((dif a z).val,0)) =
      [(1,0),(2,0)] by decide) (x 0)
  | succ n ih =>
    have hm : code x%3 = (dif (x 0) (x 1)).val := by rw [code];omega
    have hd : code x/3 = code (tail x) := by rw [code];omega
    rw [nextCols,List.map_flatMap,links,hm,hd,← ih,choices,List.flatMap_map]
    apply List.flatMap_congr
    intro a ha
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro y _
    have hh : a<3 := by
      unfold options at ha
      split at ha <;> simp at ha <;> omega
    have ht : (dif (x 0) (x 0 + (Fin.ofNat 3 a))).val = a := by
      simp [dif,Fin.ofNat,Nat.mod_eq_of_lt hh]
    simp only [Function.comp_apply,code,Fin.cons_zero,ht]
    have he := formula (x 0) (x 1) (x 0+(Fin.ofNat 3 a)) (y 0)
    rw [ht] at he
    congr 1
    exact congrArg (fun z => z + 3 * code y) he
open Finset
def Walk (n : ℕ) (x : Col n) (k : ℕ) :=
  {y : Fin (k+1) → Col n // y 0=x ∧ ∀ i : Fin k, legal (y i.castSucc) (y i.succ)}
instance {n k : ℕ} {x : Col n} : Finite (Walk n x k) := by unfold Walk;infer_instance
def splitWalk {n k : ℕ} (x : Col n) :
    Walk n x (k+1) ≃ Σ y : {y : Col n // legal x y}, Walk n y.val k where
  toFun f :=
    ⟨⟨f.val 1,by simpa [f.property.1] using f.property.2 0⟩,
      ⟨fun i => f.val i.succ,rfl,fun i => f.property.2 i.succ⟩⟩
  invFun g := ⟨Fin.cons x g.2.val,by simp,by
    intro i
    cases i using Fin.cases with
    | zero => simpa [g.2.property.1] using g.1.property
    | succ i => simpa using g.2.property.2 i⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> simp [f.property.1]
  right_inv := by
    rintro ⟨⟨y,hy⟩,⟨f,hf,hl⟩⟩
    dsimp at hf
    subst y
    rfl
lemma walkZero {n : ℕ} (x : Col n) : Nat.card (Walk n x 0) = 1 := by
  let e : Walk n x 0 := ⟨fun _ => x,rfl,fun i => Fin.elim0 i⟩
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun f g => ?_⟩,⟨e⟩⟩
  apply Subtype.ext
  funext i
  rw [show i=0 by omega]
  exact f.property.1.trans g.property.1.symm
lemma walkStep {n k : ℕ} (x : Col n) :
    (Nat.card (Walk n x (k+1)) : ℤ) =
      ((nextCols x).map (fun y => (Nat.card (Walk n y k) : ℤ))).sum := by
  classical
  let _ : Fintype {y : Col n // legal x y} := Fintype.ofFinite _
  rw [Nat.card_congr (splitWalk x),Nat.card_sigma,Nat.cast_sum]
  have he : (nextCols x).toFinset = Finset.univ.filter (legal x) := by
    ext y; simp [mem_next]
  rw [← List.sum_toFinset _ (nd_next x),he]
  symm
  apply Finset.sum_subtype
  intro y
  simp
def AllCols (n k : ℕ) :=
  {x : Fin (k+1) → Col n // ∀ i : Fin k, legal (x i.castSucc) (x i.succ)}
def splitAll (n k : ℕ) : AllCols n k ≃ Σ x : Col n, Walk n x k where
  toFun f := ⟨f.val 0,⟨f.val,rfl,f.property⟩⟩
  invFun g := ⟨g.2.val,g.2.property.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x,⟨f,hx,hf⟩⟩
    subst x
    rfl
open SimpleGraph
abbrev Cell (k : ℕ) := Fin 7 × Fin k
def fwd {k : ℕ} (x y : Cell k) :=
  x.2.val + 1 = y.2.val ∧ (x.1=y.1 ∨ x.1.val = y.1.val+1)
def grid (k : ℕ) : SimpleGraph (Cell k) where
  Adj x y := fwd x y ∨ fwd y x
  symm := by constructor; intro x y h;exact h.symm
  loopless := by constructor; intro x; unfold fwd; omega
theorem bipartite (k : ℕ) : (grid k).Colorable 2 := by
  refine ⟨Coloring.mk (fun x => (⟨x.2.val%2,by omega⟩ : Fin 2)) ?_⟩
  intro x y h
  change fwd x y ∨ fwd y x at h
  unfold fwd at h
  intro e
  have := congrArg Fin.val e
  dsimp at this
  omega
theorem connected (k : ℕ) (hk : 2 ≤ k) : (grid k).Preconnected := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let z : Fin (k+1) := ⟨0,by omega⟩
  let o : Fin (k+1) := ⟨1,by omega⟩
  have row (r : Fin 7) (j : Fin (k+1)) : (grid (k+1)).Reachable (r,z) (r,j) := by
    induction j using Fin.induction with
    | zero => exact Reachable.rfl
    | succ j ih =>
      exact ih.trans (Adj.reachable (show (grid (k+1)).Adj (r,j.castSucc) (r,j.succ) from
        Or.inl ⟨rfl,Or.inl rfl⟩))
  have col (r : Fin 7) : (grid (k+1)).Reachable (0,z) (r,z) := by
    induction r using Fin.induction with
    | zero => exact Reachable.rfl
    | succ r ih =>
      exact (ih.trans (row r.castSucc o)).trans (Adj.reachable
        (show (grid (k+1)).Adj (r.castSucc,o) (r.succ,z) from Or.inr ⟨rfl,Or.inr rfl⟩))
  intro a b
  exact ((col a.1).trans (row a.1 a.2)).symm.trans ((col b.1).trans (row b.1 b.2))
open SimpleGraph
def toCols {k : ℕ} (p : (grid (k+1)).Coloring (Fin 3)) : AllCols 6 k :=
  ⟨fun j i => p (i,j),by
    intro j
    exact ⟨fun i => (p.valid (show (grid (k+1)).Adj (i,j.castSucc) (i,j.succ)
      from Or.inl ⟨rfl,Or.inl rfl⟩)).symm,
      fun i => (p.valid (show (grid (k+1)).Adj (i.succ,j.castSucc) (i.castSucc,j.succ)
      from Or.inl ⟨rfl,Or.inr rfl⟩)).symm⟩⟩
lemma validCols {k : ℕ} (v : AllCols 6 k) (x y : Cell (k+1)) (h : fwd x y) :
    v.val x.2 x.1 ≠ v.val y.2 y.1 := by
  obtain ⟨r,a⟩ := x
  obtain ⟨s,b⟩ := y
  obtain ⟨ha,hb⟩ := h
  dsimp at *
  let j : Fin k := ⟨a.val,by omega⟩
  have hj : j.castSucc=a := rfl
  have hj' : j.succ=b := Fin.ext ha
  rw [← hj,← hj']
  rcases hb with h|h
  · subst r; exact ((v.property j).1 s).symm
  · let i : Fin 6 := ⟨s.val,by omega⟩
    have hi : i.succ=r := Fin.ext h.symm
    rw [← hi]
    exact ((v.property j).2 i).symm
def asColoring {k : ℕ} (v : AllCols 6 k) : (grid (k+1)).Coloring (Fin 3) :=
  Coloring.mk (fun x => v.val x.2 x.1) fun {x y} h =>
    Or.elim h (validCols v x y) (fun h => (validCols v y x h).symm)
def colEquiv (k : ℕ) : (grid (k+1)).Coloring (Fin 3) ≃ AllCols 6 k where
  toFun := toCols
  invFun := asColoring
  left_inv _ := rfl
  right_inv _ := rfl
def sumOp (n : ℕ) : (Col n → ℤ) →+ (Col n → ℤ) where
  toFun f x := ((nextCols x).map f).sum
  map_zero' := by
    funext x
    generalize nextCols x = ys
    induction ys <;> simp_all
  map_add' f g := by
    funext x
    change ((nextCols x).map (f+g)).sum = ((nextCols x).map f).sum+((nextCols x).map g).sum
    generalize nextCols x = ys
    induction ys <;> simp_all
    ring
def view (n : ℕ) (t : Tree) : Col n → ℤ := fun x => t.atIndex (code x)
lemma treeStep (n : ℕ) (t : Tree) (x : Col n) :
    jump n (code x) t = sumOp n (view n t) x := by
  rw [jump,← linkFormula,List.map_map]
  rfl
lemma view_init (n m : ℕ) :
    view n ((List.range m).foldl (fun t _ => grow n fun i => jump n i t) (.leaf 1 : Tree)) =
      fun x => (Nat.card (Walk n x m) : ℤ) := by
  induction m with
  | zero => funext x; simp [walkZero,view,Tree.atIndex]
  | succ m ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    funext x
    rw [view,grow_spec _ _ _ (code_lt x),treeStep,ih,walkStep]
    rfl
lemma treeFold (n : ℕ) (cs : List ℤ) (v w : Tree) :
    view n (cs.foldl (fun t c => grow n fun i => jump n i t - c*v.atIndex i) w) =
    cs.foldl (fun t c => sumOp n t - c • view n v) (view n w) := by
  induction cs generalizing w with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih]
    congr 1
    funext x
    rw [view,grow_spec _ _ _ (code_lt x),treeStep]
    rfl
noncomputable def walks (k : ℕ) : Col 6 → ℤ := fun x => Nat.card (Walk 6 x (k-1))
lemma stepWalks (k : ℕ) (hk : 1 ≤ k) : walks (k+1) = sumOp 6 (walks k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  funext x
  exact walkStep (k:=j) x
lemma treeZero (ok : testTree 6 terms = true) :
    residual (sumOp 6) (walks 7) = 0 := by
  have he : walks 7 = view 6 (initTree 6) := (view_init 6 6).symm
  rw [he,residual,← treeFold]
  funext x
  exact Tree.vanish_spec _ ok (code x)
def allSum : (Col 6 → ℤ) →+ ℤ where
  toFun f := ∑ x, f x
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]
lemma sumWalks (k : ℕ) (hk : 2 ≤ k) :
    allSum (walks k) = (Nat.card ((grid k).Coloring (Fin 3)) : ℤ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [Nat.card_congr (colEquiv j),Nat.card_congr (splitAll 6 j),Nat.card_sigma,Nat.cast_sum]
  rfl
theorem solve (ok : testTree 6 terms = true) (a : ℕ → ℤ)
    (h : ∀ k, 2 ≤ k → 48*a k = 128^k*((Nat.card ((grid k).Coloring (Fin 3)) : ℤ)+6))
    (k : ℕ) (hk : 35 ≤ k) :
    a k = ∑ i : Fin 28, answer i * a (k-(i.val+1)) := by
  apply liftCount (sumOp 6) walks stepWalks (fromZero _ _ stepWalks (treeZero ok)) allSum a _ k hk
  intro m hm
  rw [sumWalks _ hm,h m hm]
end Hardin
