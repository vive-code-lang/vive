-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Cursor.Open
import ViveProofs.Libraries.IndexedSort.Delegate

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

namespace Peek

def code (get : String) : List Instr :=
  [.step (.scalar 3 (.project 1 ⟨false,[1]⟩)) 1 1,
   .step (.call get [] [0, 3, 2] []) 2 3,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) :=
  Delegate p q code 1 (fun q => PLift (Body q Handle.code 2))

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) :=
  delegate p q 1 code 1 (fun q => body? q Handle.code 2)

theorem worker (g : Layout p q) (v : Arena) (r : UInt64) (s : Tape) (bound : k ≤ v.n) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v r k s none)) m (visit v r k).isSome
      (args v r k s (output v r k)) m := by
  obtain ⟨_,got⟩ := readCurrent (pol:=pol) (m:=m) (p:=p) g.inner.down v r bound
  apply Produces.returns
  refine Produces.start g.body (n:=4) (s:=state v r k s) ?_ rfl
  refine At.write (g.body.site 0) 3 (handleAt v r k).toUInt64 rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 2 (output v r k)) got rfl (restore_set rfl) ?_
  cases (visit v r k).isSome
  · exact At.finish (g.body.site 3) (args v r k s (output v r k)) rfl ⟨rfl,rfl,rfl⟩
  · exact At.finish (g.body.site 2) (args v r k s (output v r k)) rfl ⟨rfl,rfl,rfl⟩

end Peek

end Cursor

end ViveProofs.Libraries.BTree
