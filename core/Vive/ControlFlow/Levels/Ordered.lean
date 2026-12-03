-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Levels

/-! The published height of a declaration is the maximum of zero
    and one plus each prerequisite's published height. A cursor keeps
    the exact maximum for the prefix of prerequisites it has consumed. -/
namespace Vive.ControlFlow.Levels

variable {α : Type} {deps : Nat → List α} {find : α → Option Nat}

def Mark (s : Table) (i h : Nat) := s[i]? = some (h+2)
def Extends (s t : Table) := ∀ i h, Mark s i h → Mark t i h

theorem Extends.refl (t) : Extends t t := fun _ _ h => h

theorem Extends.trans (x : Extends a b) (y : Extends b c) : Extends a c :=
  fun _ _ h => y _ _ (x _ _ h)

inductive Read (find : α → Option Nat) (mark : Nat → Nat → Prop) (all : List α) : List α → Nat → Prop
| first : Read find mark all all 0
| next (prior : Read find mark all (x :: xs) h) (found : find x = some i) (child : mark i k) :
    Read find mark all xs (max h (k+1))

theorem Read.more (old : Read find f all rest h) (upgrade : ∀ i n, f i n → g i n) : Read find g all rest h := by
  induction old with
  | first => exact .first
  | next _ found child ih => exact .next ih found (upgrade _ _ child)

theorem Read.pending (read_ : Read find f all rest h) : rest ⊆ all := by
  induction read_ with
  | first => exact fun _ m => m
  | next _ _ _ ih => exact fun _ m => ih (List.mem_cons_of_mem _ m)

theorem Read.covers (old : Read find f all rest h) (mem : x ∈ all) :
    x ∈ rest ∨ ∃ j k, find x = some j ∧ f j k ∧ k < h := by
  induction old with
  | first => exact .inl mem
  | next _ found child ih =>
    rcases ih with m | ⟨j,k,h,hk,lt⟩
    · rcases List.mem_cons.mp m with rfl | yes
      · exact .inr ⟨_,_,found,child,by omega⟩
      · exact .inl yes
    · exact .inr ⟨j,k,h,hk,by omega⟩

theorem Read.le (read_ : Read find f all rest h)
    (cap : ∀ x ∈ all, ∀ i k, find x = some i → f i k → k < d) : h ≤ d := by
  induction read_ with
  | first => exact Nat.zero_le _
  | next old found child ih =>
    have := cap _ (old.pending List.mem_cons_self) _ _ found child
    omega

def Sound (deps : Nat → List α) (find : α → Option Nat) (s : Table) :=
  ∀ i h, Mark s i h → Read find (Mark s) (deps i) [] h

def Waiting (find : α → Option Nat) (i : Nat) (frames : List (Cursor α)) :=
  ∀ parent rest, frames = parent::rest → ∃ n xs, parent.pending = n::xs ∧ find n = some i

def PCs (frames : List (Cursor α)) := frames.map Cursor.pc

@[simp] theorem pcs_cons (x : Cursor α) (xs) : PCs (x :: xs) = x.pc :: PCs xs := rfl
@[simp] theorem resume_pcs (xs : List (Cursor α)) (h) : PCs (resume xs h) = PCs xs := by cases xs <;> rfl

inductive Active (deps : Nat → List α) (find : α → Option Nat) (s : Table) : List (Cursor α) → Prop
| nil : Active deps find s []
| cons {c : Cursor α} (active : s[c.pc]? = some 1) (fresh : c.pc ∉ PCs cs)
    (progress : Read find (Mark s) (deps c.pc) c.pending c.height)
    (edge : Waiting find c.pc cs) (tail : Active deps find s cs) : Active deps find s (c::cs)

theorem Active.marked (todo : Active deps find s cs) (m : i ∈ PCs cs) : s[i]? = some 1 := by
  induction todo with
  | nil => contradiction
  | cons active _ _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact active
    · exact ih m

theorem Active.keep (todo : Active deps find s cs) (le : Extends s t) (same : ∀ i ∈ PCs cs, t[i]? = s[i]?) :
    Active deps find t cs := by
  induction todo with
  | nil => exact .nil
  | cons active fresh progress edge _ ih =>
    exact .cons ((same _ List.mem_cons_self).trans active) fresh (progress.more le) edge
      (ih fun i m => same i (List.mem_cons_of_mem _ m))

theorem Active.resume (todo : Active deps find s cs) (wait_ : Waiting find i cs) (mark : Mark s i k) :
    Active deps find s (Levels.resume cs k) := by
  cases todo with
  | nil => exact .nil
  | @cons more c active fresh progress edge tail =>
    obtain ⟨x,xs,h,lookup⟩ := wait_ _ _ rfl
    rw [h] at progress
    refine .cons active fresh ?_ edge tail
    simp only [Cursor.advance,h,List.tail_cons]
    exact .next progress lookup mark

private theorem extends_set {s : Table} (old : s[i]? = some z) (less : z ≤ 1) (new) :
    Extends s (s.setIfInBounds i new) := by
  intro j h mark
  unfold Mark at *
  rw [Array.getElem?_setIfInBounds]
  by_cases same : i = j
  · subst j
    rw [old] at mark
    have := Option.some.inj mark
    omega
  · simp [same,mark]

private theorem active_set (todo : Active deps find s cs) (fresh : i ∉ PCs cs) (le : Extends s (s.setIfInBounds i d)) :
    Active deps find (s.setIfInBounds i d) cs := by
  refine todo.keep le (fun j h => ?_)
  have ne : i ≠ j := by intro h'; subst i; contradiction
  simp [Array.getElem?_setIfInBounds,ne]

private theorem sound_set (well : Sound deps find s) (le : Extends s (s.setIfInBounds i d))
    (here : ∀ h, d = h+2 → Read find (Mark s) (deps i) [] h) : Sound deps find (s.setIfInBounds i d) := by
  intro j h mark
  unfold Mark at mark
  rw [Array.getElem?_setIfInBounds] at mark
  split at mark
  · subst j
    split at mark <;> try contradiction
    exact (here _ (Option.some.inj mark)).more le
  exact (well _ _ mark).more le

private theorem set_eq {s : Table} {i} (h : i < s.size) (v) : s.set i v h = s.setIfInBounds i v := by
  simp [Array.setIfInBounds,h]

theorem open_ (todo : Active deps find s cs) (well : Sound deps find s) (unused : s[i]? = some 0)
    (edge : Waiting find i cs) :
    let t := s.set i 1 (Array.getElem?_eq_some_iff.mp unused).1
    Extends s t ∧ Sound deps find t ∧ Active deps find t (⟨i,deps i,0⟩ :: cs) := by
  have fresh : i ∉ PCs cs := by intro h; have := todo.marked h; rw [unused] at this; contradiction
  have more := extends_set unused (by decide) 1
  rw [set_eq]
  refine ⟨more,sound_set well more (by intros; omega),.cons ?_ fresh .first edge (active_set todo fresh more)⟩
  simp [(Array.getElem?_eq_some_iff.mp unused).1]

theorem close (todo : Active deps find s (c::cs)) (well : Sound deps find s) (empty : c.pending = []) :
    let t := s.setIfInBounds c.pc (c.height+2)
    Extends s t ∧ Sound deps find t ∧ Mark t c.pc c.height ∧ Active deps find t (resume cs c.height) := by
  cases todo with
  | cons active fresh progress edge rest =>
    rw [empty] at progress
    let t := s.setIfInBounds c.pc (c.height+2)
    have more := extends_set active (by decide) (c.height+2)
    have done : Mark t c.pc c.height := by simp [Mark,t,(Array.getElem?_eq_some_iff.mp active).1]
    exact ⟨more,sound_set well more (by intro h eq; cases Nat.add_right_cancel eq; exact progress),done,
      (active_set rest fresh more).resume edge done⟩

structure Finished (deps : Nat → List α) (find : α → Option Nat) (s t : Table) : Prop where
  size : t.size = s.size
  sound : Sound deps find t
  more : Extends s t

def Done (s : Table) (i : Nat) := ∃ h, Mark s i h

theorem publish_eq {c : Cursor α} (empty : c.pending = []) :
    walk deps find (c :: cs) s = walk deps find (resume cs c.height) (s.setIfInBounds c.pc (c.height+2)) := by
  rw [walk]
  split <;> simp_all

theorem consult {c : Cursor α} (pending : c.pending = n :: ns) : walk deps find (c :: cs) s =
    match find n with
    | none => none
    | some child =>
      match h : s[child]? with
      | none | some 1 => none
      | some 0 => walk deps find (⟨child,deps child,0⟩ :: c :: cs) (s.set child 1 (Array.getElem?_eq_some_iff.mp h).1)
      | some (height+2) => walk deps find (c.advance height :: cs) s := by
  rw [walk]
  split <;> simp_all
  cases find n <;> rfl

theorem absent {c : Cursor α} (pending : c.pending = n :: ns) (missing : find n = none) :
    walk deps find (c :: cs) s = none := by rw [consult pending,missing]

theorem stalled {c : Cursor α} {s : Table} (pending : c.pending = n :: ns) (found : find n = some j)
    (mark : s[j]? = none ∨ s[j]? = some 1) : walk deps find (c :: cs) s = none := by
  rw [consult pending,found]
  dsimp only
  split <;> simp_all

theorem descend {c : Cursor α} {s : Table} (pending : c.pending = n :: ns) (found : find n = some j)
    (mark : s[j]? = some 0) : walk deps find (c :: cs) s =
      walk deps find (⟨j,deps j,0⟩ :: c :: cs) (s.set j 1 (Array.getElem?_eq_some_iff.mp mark).1) := by
  rw [consult pending,found]
  dsimp only
  split <;> simp_all

theorem reuse {c : Cursor α} {s : Table} (pending : c.pending = n :: ns) (found : find n = some j)
    (mark : s[j]? = some (h+2)) : walk deps find (c :: cs) s = walk deps find (c.advance h :: cs) s := by
  rw [consult pending,found]
  dsimp only
  split <;> simp_all

theorem from_walk (ok : walk deps find cs s = some t) (well : Sound deps find s) (todo : Active deps find s cs) :
    Finished deps find s t ∧ ∀ i ∈ PCs cs, Done t i := by
  fun_induction walk deps find cs s
  case case1 => rw [walk] at ok; cases Option.some.inj ok; exact ⟨⟨rfl,well,.refl _⟩,by simp [PCs]⟩
  case case2 s c rest empty ih =>
    rw [publish_eq empty] at ok
    obtain ⟨more,sound,here,next⟩ := close todo well empty
    obtain ⟨out,done⟩ := ih ok sound next
    refine ⟨⟨by simpa using out.size,out.sound,more.trans out.more⟩,?_⟩
    rw [resume_pcs] at done
    exact List.forall_mem_cons.mpr ⟨⟨_,out.more _ _ here⟩,done⟩
  case case3 pending missing => rw [absent pending missing] at ok; contradiction
  case case4 pending i found miss => rw [stalled pending found (.inl miss)] at ok; contradiction
  case case5 pending i found active => rw [stalled pending found (.inr active)] at ok; contradiction
  case case6 s c rest n ns head i found fresh ih =>
    rw [descend head found fresh] at ok
    have edge : Waiting find i (c::rest) := by
      intro parent _ eq; cases (List.cons.inj eq).1; exact ⟨_,_,head,found⟩
    obtain ⟨more,sound,next⟩ := open_ todo well fresh edge
    obtain ⟨out,done⟩ := ih ok sound next
    exact ⟨⟨by simpa using out.size,out.sound,more.trans out.more⟩,fun j m => done j (List.mem_cons_of_mem _ m)⟩
  case case7 s c rest n ns head i found h mark ih =>
    rw [reuse head found mark] at ok
    have edge : Waiting find i (c::rest) := by
      intro parent _ eq; cases (List.cons.inj eq).1; exact ⟨_,_,head,found⟩
    exact ih ok well (todo.resume edge mark)

theorem from_visit (ok : visit deps find i s = some t) (well : Sound deps find s) :
    Finished deps find s t ∧ Done t i := by
  unfold visit at ok
  split at ok <;> try contradiction
  · rename_i fresh
    obtain ⟨more,sound,next⟩ := open_ (cs := []) .nil well fresh (by simp [Waiting])
    obtain ⟨out,done⟩ := from_walk ok sound next
    exact ⟨⟨by simpa using out.size,out.sound,more.trans out.more⟩,done _ List.mem_cons_self⟩
  · rename_i h mark
    cases Option.some.inj ok
    exact ⟨⟨rfl,well,.refl _⟩,_,mark⟩

theorem from_scan (ok : scan deps find s a n = some t) (well : Sound deps find s) :
    Finished deps find s t ∧ ∀ i, a ≤ i → i < a+n → Done t i := by
  induction n generalizing s a with
  | zero =>
    cases Option.some.inj ok
    exact ⟨⟨rfl,well,.refl _⟩,by intros; omega⟩
  | succ n ih =>
    obtain ⟨u,call,ran⟩ := Option.bind_eq_some.mp ok
    obtain ⟨first,h,done⟩ := from_visit call well
    obtain ⟨full,all⟩ := ih ran first.sound
    refine ⟨⟨full.size.trans first.size,full.sound,first.more.trans full.more⟩,fun i low hi => ?_⟩
    by_cases same : i = a
    · subst i; exact ⟨h,full.more _ _ done⟩
    exact all _ (by omega) (by omega)

theorem initial (deps : Nat → List α) (find) (n) : Sound deps find (Array.replicate n 0) := by
  intro i h m
  simp only [Mark,Array.getElem?_replicate] at m
  split at m <;> simp_all

def height (s : Table) (i : Nat) := s[i]?.getD 0

theorem solved (ok : solve deps find n = some out) :
    out.size = n ∧ ∀ i < n, Read find (fun j h => out[j]? = some h) (deps i) [] (height out i) := by
  obtain ⟨t,ran,eq⟩ := Option.bind_eq_some.mp ok
  cases Option.some.inj eq
  obtain ⟨valid,all⟩ := from_scan ran (initial deps find n)
  have map_ (i h) (m : Mark t i h) : (t.map (·-2))[i]? = some h := by
    unfold Mark at m
    rw [Array.getElem?_map,m]; simp
  refine ⟨by simpa using valid.size,fun i hi => ?_⟩
  obtain ⟨h,done⟩ := all i (by omega) (by omega)
  have level := valid.sound _ _ done
  rw [height,map_ i h done,Option.getD_some]
  exact level.more map_

def Ranks (deps : Nat → List α) (find : α → Option Nat) (n : Nat) (r : Nat → Nat) :=
  ∀ i < n, ∀ name ∈ deps i, ∃ j, j < n ∧ find name = some j ∧ r j < r i

theorem ranks (ok : solve deps find n = some out) : Ranks deps find n (height out) := by
  obtain ⟨size,all⟩ := solved ok
  intro i hi name m
  rcases (all i hi).covers m with bad | ⟨j,k,found,eq,le⟩
  · contradiction
  have in_ := (Array.getElem?_eq_some_iff.mp eq).1
  exact ⟨j,by omega,found,by simpa [height,eq] using le⟩

/-- The solver returns the pointwise smallest nonnegative ranking. -/
theorem least (ok : solve deps find n = some out) (other : Ranks deps find n r) (hi : i < n) :
    height out i ≤ r i := by
  have h := (solved ok).2 i hi
  apply h.le
  intro name mem j k found child
  obtain ⟨dst,in_,eq,lt⟩ := other _ hi _ mem
  cases Option.some.inj (eq.symm.trans found)
  have le := least ok other in_
  rw [height,child,Option.getD_some] at le
  omega
termination_by r i
decreasing_by assumption

end Vive.ControlFlow.Levels
