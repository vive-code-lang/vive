-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Cursor.Peek
import ViveProofs.Libraries.IndexedSort.Records

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Cursor

open Traversal

namespace Advance

def code (step : String) : List Instr :=
  [.step (.unpack 2 [4, 5, 6]) 1 1,
   .step (.borrow 3 1 ⟨true,[0]⟩) 2 2,
   .step (.call step [] [3, 4, 0, 5] []) 5 5,
   .step (.pack 2 [4, 5, 6]) 4 4,
   .ret true,
   .step (.endLoans [3]) 3 3]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 4 (Side.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 2 code 4 (Side.inspect p)
def args (v : Arena) (r : UInt64) (k : Nat) (s : Tape) :=
  #[word r,ref v.object,some (image v r k s)]

/-- The step takes the same direction as the path in the cursor. -/
theorem worker (g : Layout p q) (ready : Prepared v r s k) :
    ∃ fuel t, Returns p pol fuel (Machine.frame q (args v r k s)) m true
      (args v r (after v r k) t) m ∧ Prepared v r t (after v r k) ∧ s.path.Same t.path := by
  let j := after v r k
  let h := handleAt v r k
  obtain ⟨_,t,step,ok,same⟩ := Side.worker (pol:=pol) (m:=m) g.inner v s r j h ready.ready
  have ran : ∃ n, Returns p pol n (Machine.frame q (args v r k s)) m true (args v r j t) m := by
    apply Produces.returns
    let input := ((Bank.empty.put 0 r).set 1 (ref v.object)).set 2 (some (image v r k s))
    refine Produces.start g.body (n:=7) (s:=input) ?_ rfl
    refine Records.unpack (g.body.site 0) [s.value,.word h.toUInt64,.word r] rfl ?_
    refine At.borrow (g.body.site 1) v.table rfl ?_
    refine At.call g.target (g.body.site 2) (fun b => (b.set 4 (some t.value)).set 5 (reg (handleAt v r j)))
      step rfl (restore_pair rfl) ?_
    refine At.clear (g.body.site 5) 3 rfl ?_
    refine Records.pack (g.body.site 3) [t.value,.word (handleAt v r j).toUInt64,.word r] rfl ?_
    exact At.finish (g.body.site 4) (args v r j t) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨fuel,proof⟩ := ran
  exact ⟨fuel,t,proof,ok,same⟩

end Advance

namespace Next

def code (peek advance : String) : List Instr :=
  [.step (.call peek [] [0, 1, 2] []) 1 4,
   .step (.scalar 3 (.project 1 ⟨false,[2]⟩)) 2 2,
   .step (.call advance [] [3, 0, 1] []) 3 4,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  get : Target p
  step : Target p
  body : Body q (code get.name step.name) 1
  peek : Peek.Layout p get.proc
  advance : Advance.Layout p step.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 0
  let b ← target p q 2
  return ⟨a,b,(← body? q (code a.name b.name) 1).down,← Peek.inspect p a.proc,← Advance.inspect p b.proc⟩

def Result (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (r : UInt64) (k : Nat) (t : Tape) :=
  ∃ fuel out, Returns p pol fuel (Machine.frame q (args v r k t none)) m (visit v r k).isSome
    (args v r (after v r k) out (output v r k)) m ∧ Prepared v r out (after v r k) ∧ t.path.Same out.path ∧
      (visit v r k = none → out = t)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (v : Arena) (r : UInt64) (k : Nat) (s : Tape)
include g

theorem worker (ready : Prepared v r s k) : Result p pol q m v r k s := by
  let j := after v r k
  let val := output v r k
  obtain ⟨_,got⟩ := Peek.worker (m:=m) (pol:=pol) g.peek v r s ready.bound
  let P : Post := fun ok vals mem => ∃ t, ok=(visit v r k).isSome ∧ vals=args v r j t val ∧ mem=m ∧
    Prepared v r t j ∧ s.path.Same t.path ∧ (visit v r k = none → t = s)
  have run : Produces p pol (Machine.frame q (args v r k s none)) m P := by
    refine Produces.start g.body (n:=4) (s:=state v r k s) ?_ rfl
    refine At.call g.get (g.body.site 0) (·.set 2 val) got rfl (restore_set rfl) ?_
    cases hit : visit v r k with
    | none =>
      have stay : j=k := by simp [j,after,hit]
      refine At.finish (g.body.site 4) (args v r k s val) rfl ?_
      exact ⟨s,by simp [hit],by rw [stay],rfl,by rw [stay];exact ready,.refl _,fun _ => rfl⟩
    | some i =>
      obtain ⟨_,t,step,ok,same⟩ := Advance.worker (pol:=pol) (m:=m) g.advance ready
      refine At.write (g.body.site 1) 3 r rfl ?_
      refine At.call g.step (g.body.site 2) (·.set 1 (some (image v r j t))) step rfl (restore_set rfl) ?_
      exact At.finish (g.body.site 3) (args v r j t val) rfl ⟨t,by simp [hit],rfl,rfl,ok,same,by simp [hit]⟩
  obtain ⟨fuel,_,_,_,ran,t,rfl,rfl,rfl,ok,same,spent⟩ := run
  exact ⟨fuel,t,ran,ok,same,spent⟩

end Next

end Cursor

end ViveProofs.Libraries.BTree
