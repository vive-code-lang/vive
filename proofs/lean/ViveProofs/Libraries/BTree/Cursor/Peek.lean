-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Cursor.Next

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Cursor

open Traversal

namespace Peek

def code (get : String) : List Instr :=
  [.step (.unpack 1 [3, 4, 5]) 1 1,
   .step (.cmp .eq (.reg 4) (.lit 0)) 2 4,
   .step (.pack 1 [3, 4, 5]) 3 3,
   .ret false,
   .step (.call get [] [0, 4, 2] []) 5 7,
   .step (.pack 1 [3, 4, 5]) 6 6,
   .ret true,
   .step (.pack 1 [3, 4, 5]) 8 8,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  get : Target p
  body : Body q (code get.name) 3
  reader : Body get.proc Handle.code 2

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 4
  return ⟨a,(← body? q (code a.name) 3).down,(← body? a.proc Handle.code 2).down⟩

def open_ (v : Arena) (r : UInt64) (k : Nat) (s : Tape) :=
  (((Bank.empty.set 0 (ref v.object)).set 3 (some s.value)).set 4 (reg (handleAt v r k))).put 5 r

theorem worker (g : Layout p q) (v : Arena) (r : UInt64) (s : Tape) (bound : k ≤ v.n) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v r k s none)) m (visit v r k).isSome
      (args v r k s (output v r k)) m := by
  let a := state v r k s
  let h := handleAt v r k
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=6) (s:=a) ?_ rfl
  refine At.advance (g.body.site 0) (ok:=true) (t:=open_ v r k s) (after:=m) rfl ?_
  refine testZero (g.body.site 1) (handle_ok (r:=r) bound) rfl ?_ ?_
  · intro zero_
    have sel : visit v r k = none := by
      cases h_ : visit v r k with
      | none => rfl
      | some i => simp [handleAt,h_,handle] at zero_
    refine At.advance (g.body.site 2) (ok:=true) (t:=a) (after:=m) rfl ?_
    refine At.finish (g.body.site 3) (args v r k s none) rfl ?_
    simp [output,sel,binding,StructuralKeys.Owned.output]
  · intro ne
    cases hit : visit v r k with
    | none => simp [handleAt,hit] at ne
    | some i =>
      let val := ref (v.pair i)
      obtain ⟨_,got⟩ := Handle.worker (pol:=pol) (m:=m) (p:=p) g.reader (live bound hit).1
      unfold Handle.args at got
      rw [show handle v.toStore i = h by simp [h,handleAt,hit]] at got
      refine At.call g.get (g.body.site 4) (·.set 2 val) got rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
      refine At.advance (g.body.site 5) (ok:=true) (t:=a.set 2 val) (after:=m) rfl ?_
      refine At.finish (g.body.site 6) (args v r k s val) rfl ?_
      simp [output,hit,binding,val,ref,StructuralKeys.Owned.output]

end Peek

end Cursor

end ViveProofs.Libraries.BTree
