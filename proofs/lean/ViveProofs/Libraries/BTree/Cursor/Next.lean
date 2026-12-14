-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Cursor.Open
import ViveProofs.Libraries.BTree.Records

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Cursor

open Traversal

def args (v : Arena) (r : UInt64) (k : Nat) (s : Tape) (pair : Option Value) :=
  #[ref v.object,some (image v r k s),pair]

def state (v : Arena) (r : UInt64) (k : Nat) (s : Tape) := (Bank.empty.set 0 (ref v.object)).set 1 (some (image v r k s))
abbrev output (v : Arena) (r : UInt64) (k : Nat) := binding v.toStore (visit v r k)

theorem readCurrent (reader : Body q Handle.code 2) (v : Arena) (r : UInt64) (bound : k ≤ v.n) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[ref v.object,reg (handleAt v r k),none])
      m (visit v r k).isSome #[ref v.object,reg (handleAt v r k),output v r k] m := by
  cases hit : visit v r k with
  | none =>
    simpa [handleAt,output,hit,binding,reg,word] using Handle.empty (p:=p) (pol:=pol) (m:=m) v reader
  | some i =>
    simpa [Handle.args,handleAt,output,hit,binding,ref] using Handle.worker (p:=p) (pol:=pol) (m:=m) reader (live bound hit).1

namespace Next

def code (get step : String) : List Instr :=
  [.step (.scalar 3 (.project 1 ⟨false,[1]⟩)) 1 1,
   .step (.call get [] [0, 3, 2] []) 2 7,
   .step (.borrow 4 0 ⟨true,[0]⟩) 3 3,
   .step (.unpack 1 [5, 6, 7]) 4 4,
   .step (.call step [] [4, 5, 7, 6] []) 8 8,
   .step (.pack 1 [5, 6, 7]) 6 6,
   .ret true,
   .ret false,
   .step (.endLoans [4]) 5 5]

structure Layout (p : Checked) (q : CheckedProc) where
  get : Target p
  take : Target p
  body : Body q (code get.name take.name) 5
  reader : Body get.proc Handle.code 2
  advance : Side.Layout p take.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 1
  let b ← target p q 4
  return ⟨a,b,(← body? q (code a.name b.name) 5).down,(← body? a.proc Handle.code 2).down,← Side.inspect p b.proc⟩

def Result (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (r : UInt64) (k : Nat) (t : Tape) :=
  ∃ fuel out, Returns p pol fuel (Machine.frame q (args v r k t none)) m (visit v r k).isSome
    (args v r (after v r k) out (output v r k)) m ∧ Prepared v r out (after v r k) ∧ t.path.Same out.path ∧
      (visit v r k = none → out = t)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (v : Arena) (r : UInt64) (k : Nat) (s : Tape)
include g

private theorem empty (bound : k ≤ v.n) (end_ : visit v r k = none) :
    ∃ cost, Returns p pol cost (Machine.frame q (args v r k s none)) m false (args v r k s none) m := by
  obtain ⟨_,got⟩ := readCurrent (pol:=pol) (m:=m) (p:=p) g.reader v r bound
  simp only [output,end_,Option.isSome_none,binding,Option.map_none] at got
  apply Produces.returns
  refine Produces.start g.body (n:=8) (s:=state v r k s) ?_ rfl
  refine At.write (g.body.site 0) 3 (handleAt v r k).toUInt64 rfl ?_
  refine At.call g.get (g.body.site 1) (·.set 2 none) got rfl (restore_set rfl) ?_
  exact At.finish (g.body.site 7) (args v r k s none) rfl ⟨rfl,rfl,rfl⟩

private theorem present (ready : Prepared v r s k) (hit : visit v r k = some i) :
    ∃ cost t, Returns p pol cost (Machine.frame q (args v r k s none)) m true
      (args v r (after v r k) t (ref (v.pair i))) m ∧ Prepared v r t (after v r k) ∧ s.path.Same t.path := by
  let val := ref (v.pair i)
  let h := handleAt v r k
  let j := after v r k
  obtain ⟨_,got⟩ := readCurrent (pol:=pol) (m:=m) (p:=p) g.reader v r ready.bound
  simp only [output,hit,Option.isSome_some,binding,Option.map_some] at got
  obtain ⟨_,t,step,ok,same⟩ := Side.worker (pol:=pol) (m:=m) g.advance v s r j h ready.ready
  have ran : ∃ fuel, Returns p pol fuel (Machine.frame q (args v r k s none)) m true (args v r j t val) m := by
    apply Produces.returns
    refine Produces.start g.body (n:=8) (s:=state v r k s) ?_ rfl
    refine At.write (g.body.site 0) 3 h.toUInt64 rfl ?_
    refine At.call g.get (g.body.site 1) (·.set 2 val) got rfl (restore_set rfl) ?_
    refine At.borrow (g.body.site 2) v.table rfl ?_
    refine Records.unpack (g.body.site 3) [s.value,.word h.toUInt64,.word r] rfl ?_
    refine At.call g.take (g.body.site 4) (fun b => (b.set 5 (some t.value)).set 6 (reg (handleAt v r j))) step rfl
      (restore_pair rfl) ?_
    refine At.clear (g.body.site 8) 4 rfl ?_
    refine Records.pack (g.body.site 5) [t.value,.word (handleAt v r j).toUInt64,.word r] rfl ?_
    exact At.finish (g.body.site 6) (args v r j t val) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,proof⟩ := ran
  exact ⟨cost,t,proof,ok,same⟩

theorem worker (ready : Prepared v r s k) : Result p pol q m v r k s := by
  unfold Result output
  cases sel : visit v r k with
  | none =>
    rw [show after v r k = k by simp [after,sel]]
    obtain ⟨fuel,ran⟩ := empty (pol:=pol) (m:=m) g v r k s ready.bound sel
    exact ⟨fuel,s,ran,ready,.refl _,fun _ => rfl⟩
  | some i =>
    obtain ⟨fuel,out,ran,ok,same⟩ := present (pol:=pol) (m:=m) g v r k s ready sel
    exact ⟨fuel,out,ran,ok,same,by simp⟩

end Next

end Cursor

end ViveProofs.Libraries.BTree
