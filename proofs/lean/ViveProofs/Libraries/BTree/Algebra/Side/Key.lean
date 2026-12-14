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
  [.step (.borrow 4 0 ⟨true,[0]⟩) 1 1,
   .step (.cmp .eq (.reg 2) (.lit 0)) 2 6,
   .step (.unpack 1 [6]) 3 3,
   .step (.call peek [] [4, 6, 5] []) 4 11,
   .step (.pack 1 [6]) 5 5,
   .jump 9,
   .step (.unpack 1 [7]) 7 7,
   .step (.call step [] [4, 7, 5] []) 8 13,
   .step (.pack 1 [7]) 9 9,
   .step (.borrow 3 5 ⟨true,[0]⟩) 15 15,
   .ret true,
   .step (.pack 1 [6]) 16 16,
   .ret false,
   .step (.pack 1 [7]) 17 17,
   .ret false,
   .step (.endLoans [4, 5]) 10 10,
   .step (.endLoans [4]) 12 12,
   .step (.endLoans [4]) 14 14]

structure Layout (p : Checked) (q : CheckedProc) where
  peek : Target p
  step : Target p
  body : Body q (code peek.name step.name) 4
  peekJob : Cursor.Peek.Layout p peek.proc
  stepJob : Cursor.Next.Layout p step.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let peek ← target p q 3
  let step ← target p q 7
  let body ← body? q (code peek.name step.name) 4
  return ⟨peek,step,body.down,
    ← Cursor.Peek.inspect p peek.proc,
    ← Cursor.Next.inspect p step.proc⟩

private def inputs (v : Arena) (cur : Value) (k : Bool) (out : Option Value) :=
  #[Shared.loan v,some (Shared.wrap cur),word (number k),out]

/-- Both branches open exactly the held cursor. A returned resident
    supplies its key after the updated cursor has been put back. -/
private theorem lift (v : Arena) (k : Bool) (get : Bool → Target p)
    (w : Body q (code (get false).name (get true).name) 4)
    (run_ : Returns p pol fuel (Machine.frame (get k).proc #[ref v.object,some s,none]) m rank.isSome
      #[ref v.object,some t,binding v.toStore rank] m) :
    ∃ cost, Returns p pol cost (Machine.frame q (inputs v s k none)) m rank.isSome (inputs v t k (member v.toStore rank)) m := by
  let init := ((Bank.empty.set 0 (Shared.loan v)).set 1 (some (Shared.wrap s))).put 2 (number k)
  apply Produces.returns
  refine Produces.start w (n:=8) (s:=init) ?_ rfl
  refine At.borrow (w.site 0) v.object rfl ?_
  refine At.advance (w.site 1) (ok:=!k) (t:=init.set 4 (ref v.object)) (after:=m) (by cases k <;> rfl) ?_
  cases k
  · refine Records.unpack (w.site 2) [s] rfl ?_
    refine At.call (get false) (w.site 3) (fun b => (b.set 6 (some t)).set 5 (binding v.toStore rank)) run_ rfl (restore_pair rfl) ?_
    cases rank with
    | none =>
      refine Records.pack (w.site 11) [t] rfl ?_
      refine At.clear (w.site 16) 4 rfl ?_
      exact At.finish (w.site 12) (inputs v t false none) rfl ⟨rfl,rfl,rfl⟩
    | some i =>
      refine Records.pack (w.site 4) [t] rfl ?_
      refine At.jump (w.site 5) ?_
      refine At.borrow (w.site 9) (v.key i) rfl ?_
      refine At.endLoans (w.site 15) rfl ?_
      exact At.finish (w.site 10) (inputs v t false (ref (v.key i))) rfl ⟨rfl,rfl,rfl⟩
  · refine Records.unpack (w.site 6) [s] rfl ?_
    refine At.call (get true) (w.site 7) (fun b => (b.set 7 (some t)).set 5 (binding v.toStore rank)) run_ rfl (restore_pair rfl) ?_
    cases rank with
    | none =>
      refine Records.pack (w.site 13) [t] rfl ?_
      refine At.clear (w.site 17) 4 rfl ?_
      exact At.finish (w.site 14) (inputs v t true none) rfl ⟨rfl,rfl,rfl⟩
    | some i =>
      refine Records.pack (w.site 8) [t] rfl ?_
      refine At.borrow (w.site 9) (v.key i) rfl ?_
      refine At.endLoans (w.site 15) rfl ?_
      exact At.finish (w.site 10) (inputs v t true (ref (v.key i))) rfl ⟨rfl,rfl,rfl⟩

def args (v : Arena) (i : Nat) (s : Tape) (k : Bool) (x : Option Value) := inputs v (path v i s) k x

def post (v : Arena) (i : Nat) (s : Tape) (k : Bool) (m : Memory) : Post :=
  fun ok vals mem =>
    let j := successor v i k
    ∃ d, ok = (visit v 0 i).isSome ∧ vals = args v j d k (key v i) ∧ mem = m ∧ Prepared v 0 d j ∧ s.path.Same d.path ∧
      (k = false → d = s)

theorem worker (g : Layout p q) (h : Prepared v 0 s i) (k : Bool) :
    Produces p pol (Machine.frame q (args v i s k none)) m (post v i s k m) := by
  let pick := fun (next_ : Bool) => if next_ then g.step else g.peek
  cases k
  · obtain ⟨_,run_⟩ := Cursor.Peek.worker (pol:=pol) (m:=m) g.peekJob v 0 s h.bound
    obtain ⟨cost,ran⟩ := lift v false pick g.body run_
    exact ⟨cost,_,_,_,ran,s,rfl,rfl,rfl,h,.refl _,fun _ => rfl⟩
  · obtain ⟨_,d,run_,ok,same,_⟩ := Cursor.Next.worker (m:=m) (pol:=pol) g.stepJob v 0 i s h
    obtain ⟨cost,ran⟩ := lift v true pick g.body run_
    exact ⟨cost,_,_,_,ran,d,rfl,rfl,rfl,ok,same,by simp⟩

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
