-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Read
import ViveProofs.Libraries.BTree.Shared.Set.Open
import ViveProofs.Libraries.BTree.Cursor.Peek

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Side

abbrev value (v : Arena) (i : Nat) (s : Tape) := Shared.wrap (path v i s)
abbrev own (v : Arena) (i : Nat) (s : Tape) := some (value v i s)
def key (v : Arena) (i : Nat) := member v.toStore (visit v 0 i)
def successor (v : Arena) (i : Nat) (move : Bool) := if move then after v 0 i else i

namespace Key

def code (peek step : String) : List Instr :=
  [.step (.borrow 6 0 ⟨true,[0]⟩) 1 1,
   .step (.unpack 1 [4]) 2 2,
   .step (.cmp .eq (.reg 2) (.lit 0)) 3 5,
   .step (.call peek [] [6, 4, 5] []) 4 11,
   .jump 6,
   .step (.call step [] [6, 4, 5] []) 6 11,
   .step (.borrow 3 5 ⟨true,[0]⟩) 7 7,
   .jump 14,
   .step (.pack 1 [4]) 9 9,
   .jump 16,
   .ret true,
   .step (.pack 1 [4]) 12 12,
   .jump 18,
   .ret false,
   .step (.endLoans [5]) 15 15,
   .jump 8,
   .step (.endLoans [6]) 17 17,
   .jump 10,
   .step (.endLoans [6]) 19 19,
   .jump 13]

structure Layout (p : Checked) (q : CheckedProc) where
  peek : Target p
  step : Target p
  body : Body q (code peek.name step.name) 3
  peekJob : Cursor.Peek.Layout p peek.proc
  stepJob : Cursor.Next.Layout p step.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let peek ← target p q 3
  let step ← target p q 5
  let body ← body? q (code peek.name step.name) 3
  return ⟨peek,step,body.down,
    ← Cursor.Peek.inspect p peek.proc,
    ← Cursor.Next.inspect p step.proc⟩

def args (v : Arena) (i : Nat) (s : Tape) (k : Bool) (x : Option Value) := #[Shared.loan v,own v i s,word (number k),x]

def post (v : Arena) (i : Nat) (s : Tape) (k : Bool) (m : Memory) : Post :=
  fun ok vals mem =>
    let j := successor v i k
    ∃ d, ok = (visit v 0 i).isSome ∧ vals = args v j d k (key v i) ∧ mem = m ∧ Prepared v 0 d j ∧ s.path.Same d.path ∧
      (k = false → d = s)

def start (v : Arena) (i : Nat) (s : Tape) (k : Bool) :=
  ((Bank.empty.set 0 (Shared.loan v)).set 1 (own v i s)).put 2 (number k)
def next_ (v : Arena) (k : Bool) (cur : Value) (rank : Option Nat) :=
  ((((Bank.empty.set 0 (Shared.loan v)).put 2 (number k)).set 4 (some cur)).set 5 (binding v.toStore rank)).set 6 (ref v.object)

private theorem finish (g : Layout p q) (v : Arena) (i : Nat) (s d : Tape) (k : Bool)
    (h : Prepared v 0 d (successor v i k)) (same : s.path.Same d.path) (held : k = false → d = s) :
    let rank := visit v 0 i
    let val := path v (successor v i k) d
    At p pol q 7 (if rank.isSome then 6 else 11) m (next_ v k val rank) (post v i s k m) := by
  let j := successor v i k
  let val := path v j d
  dsimp only
  cases eq : visit v 0 i with
  | none =>
    refine Records.pack (g.body.site 11) [val] rfl (At.jump (g.body.site 12) ?_)
    refine At.clear (g.body.site 18) 6 rfl (At.jump (g.body.site 19) ?_)
    exact At.finish (g.body.site 13) (args v j d k none) rfl ⟨d,by rw [eq];rfl,by unfold key;rw [eq];rfl,rfl,h,same,held⟩
  | some x =>
    refine At.borrow (g.body.site 6) (v.key x) rfl (At.jump (g.body.site 7) ?_)
    refine At.clear (g.body.site 14) 5 rfl (At.jump (g.body.site 15) ?_)
    refine Records.pack (g.body.site 8) [val] rfl (At.jump (g.body.site 9) ?_)
    refine At.clear (g.body.site 16) 6 rfl (At.jump (g.body.site 17) ?_)
    exact At.finish (g.body.site 10) (args v j d k (ref (v.key x))) rfl ⟨d,by rw [eq];rfl,by unfold key;rw [eq];rfl,rfl,h,same,held⟩

theorem worker (g : Layout p q) (h : Prepared v 0 s i) (k : Bool) :
    Produces p pol (Machine.frame q (args v i s k none)) m (post v i s k m) := by
  let val := binding v.toStore (visit v 0 i)
  refine Produces.start g.body (n:=7) (s:=start v i s k) ?_ rfl
  refine At.borrow (g.body.site 0) v.object rfl ?_
  refine Records.unpack (g.body.site 1) [path v i s] rfl ?_
  refine At.advance (g.body.site 2) (ok:=!k) (t:=next_ v k (path v i s) none) (after:=m) (by cases k <;> rfl) ?_
  cases k
  · obtain ⟨_,run_⟩ := Cursor.Peek.worker (pol:=pol) (m:=m) g.peekJob v 0 s h.bound
    refine At.call g.peek (g.body.site 3) (fun _ => next_ v false (path v i s) (visit v 0 i)) run_ rfl (by exact Nat.le_refl 3) ?_ ?_
    · exact restore_set (j:=5) (v:=val) (by simp) rfl
    have done_ := finish (m:=m) (pol:=pol) g v i s s false h (.refl _) (fun _ => rfl)
    simp only [successor,Bool.false_eq_true,↓reduceIte] at done_
    by_cases hit : (visit v 0 i).isSome
    · simp only [hit,↓reduceIte] at done_ ⊢
      exact At.jump (g.body.site 4) done_
    · simp only [Bool.eq_false_iff.mpr hit,Bool.false_eq_true,↓reduceIte] at done_ ⊢
      exact done_
  · obtain ⟨_,d,run_,ok,same,_⟩ := Cursor.Next.worker (m:=m) (pol:=pol) g.stepJob v 0 i s h
    let cur := path v (after v 0 i) d
    refine At.call g.step (g.body.site 5) (fun _ => next_ v true cur (visit v 0 i)) run_ rfl (by exact Nat.le_refl 3) ?_ ?_
    · exact restore_pair (i:=4) (j:=5) (first:=some cur) (second:=val) (by simp) (by simp) rfl
    exact finish g v i s d true ok same (by simp)

theorem peek (g : Layout p q) (h : Prepared v 0 s i) :
    ∃ cost, Returns p pol cost (Machine.frame q (args v i s false none)) m (visit v 0 i).isSome (args v i s false (key v i)) m := by
  obtain ⟨n,_,_,_,ran,t,rfl,rfl,rfl,_,_,eq⟩ := worker (m:=m) (pol:=pol) g h false
  rw [eq rfl] at ran
  exact ⟨n,ran⟩

theorem take (g : Layout p q) (h : Prepared v 0 s i) (lt : i < v.n) :
    ∃ cost t, Returns p pol cost (Machine.frame q (args v i s true none)) m true
      (args v (i+1) t true (ref (v.key i))) m ∧ Prepared v 0 t (i+1) ∧ s.path.Same t.path := by
  obtain ⟨n,_,_,_,ran,t,rfl,rfl,rfl,ok,same,_⟩ := worker (m:=m) (pol:=pol) g h true
  simp only [key,Read.forward lt,successor,↓reduceIte,Read.moved lt] at ran ok
  exact ⟨n,t,ran,ok,same⟩

end Key

end Side

end Algebra

end ViveProofs.Libraries.BTree
