-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Range.Build
import ViveProofs.Libraries.BinaryHeap.Range.Drain
import ViveProofs.Libraries.IndexedSort.Records

namespace ViveProofs.Libraries.BinaryHeap.Vector

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
open StructuralKeys (Plan)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def fromCode (build : String) : List Instr :=
  [.step (.set 3 (.lit 0)) 1 1,
   .step (.len 2 0) 2 2,
   .step (.call build [] [0, 3, 2] []) 3 5,
   .step (.pack 1 [0]) 4 4,
   .ret true,
   .ret false]
def intoCode (drain : String) : List Instr :=
  [.step (.unpack 0 [1]) 1 1,
   .step (.set 2 (.lit 0)) 2 2,
   .step (.len 3 1) 3 3,
   .step (.call drain [] [1, 2, 3] []) 4 5,
   .ret true,
   .step (.pack 0 [1]) 6 6,
   .ret false]

abbrev From (p : Checked) (q : CheckedProc) (k : Plan) := Delegate p q fromCode 2 (fun q => Range.Build p q k)
def from? (p : Checked) (q : CheckedProc) (k : Plan) := delegate p q 2 fromCode 2 (fun q => Range.build? p q k)
abbrev Into (p : Checked) (q : CheckedProc) (k : Plan) := Delegate p q intoCode 2 (fun q => Range.Drain p q k)
def into? (p : Checked) (q : CheckedProc) (k : Plan) := delegate p q 3 intoCode 2 (fun q => Range.drain? p q k)

def args (v : Value) := #[some v,none]
def out (v : Value) := #[none,some v]

def heap (k : Plan) (cap : Nat) (xs : Storage) (m : Memory) : Post := fun ok fields after =>
  ∃ ys, ok=true ∧ fields=out (object cap ys) ∧ after=m ∧ Repaired k xs.size xs ys

def sorted (k : Plan) (cap : Nat) (xs : Storage) (m : Memory) : Post := fun ok fields after =>
  ∃ ys, ok=true ∧ fields=out (.buffer cap ys) ∧ after=m ∧ ys.size=xs.size ∧ Ready k ys ∧
    Moves xs.size (contents xs) (contents ys) ∧ Sorted k.order (contents ys) xs.size

theorem adopt (g : From p q k) (a : Ready k xs) (cap : Nat) :
    Produces p pol (Machine.frame q (args (.buffer cap xs))) m (heap k cap xs m) := by
  obtain ⟨_,_,_,mem,ran,ys,rfl,rfl,eq,change,proof⟩ :=
    Range.build (b:=0) (n:=xs.size) (m:=m) (pol:=pol) (cap:=cap) g.inner a (Nat.le_refl _)
  subst mem
  refine Produces.start g.body (n:=4) (s:=Bank.empty.set 0 (some (.buffer cap xs))) ?_ rfl
  refine At.write (g.body.site 0) 3 0 rfl ?_
  refine At.write (g.body.site 1) 2 xs.size.toUInt64 rfl ?_
  refine At.call g.target (g.body.site 2) (·.set 0 (some (.buffer cap ys))) ran rfl (restore_set rfl) ?_
  refine Records.pack (g.body.site 3) [.buffer cap ys] rfl ?_
  exact At.finish (g.body.site 4) (out (object cap ys)) rfl
    ⟨ys,rfl,rfl,rfl,change.size,change.ready,proof.moves,proof.heap .empty rfl⟩

theorem sort (g : Into p q k) (a : Ordered k xs) (cap : Nat) :
    Produces p pol (Machine.frame q (args (object cap xs))) m (sorted k cap xs m) := by
  obtain ⟨_,_,_,mem,ran,ys,rfl,rfl,eq,change,proof⟩ :=
    Range.drain (b:=0) (n:=xs.size) (m:=m) (pol:=pol) (cap:=cap) g.inner a.toReady (Nat.le_refl _)
  subst mem
  refine Produces.start g.body (n:=4) (s:=Bank.empty.set 0 (some (object cap xs))) ?_ rfl
  refine Records.unpack (g.body.site 0) [.buffer cap xs] rfl ?_
  refine At.write (g.body.site 1) 2 0 rfl ?_
  refine At.write (g.body.site 2) 3 xs.size.toUInt64 rfl ?_
  refine At.call g.target (g.body.site 3) (fun t => (t.set 1 (some (.buffer cap ys))).set 3 (reg (min xs.size 1)))
    ran rfl (restore_pair rfl) ?_
  exact At.finish (g.body.site 4) (out (.buffer cap ys)) rfl
    ⟨ys,rfl,rfl,rfl,change.size,change.ready,proof.moves,proof.sorted a.tree .empty rfl⟩

end ViveProofs.Libraries.BinaryHeap.Vector
