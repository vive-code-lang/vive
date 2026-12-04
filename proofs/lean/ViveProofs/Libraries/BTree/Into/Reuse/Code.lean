-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Reuse.Store
import ViveProofs.Libraries.BTree.Into.Step.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Reuse

def code : List Instr :=
  [.step (.unpack 0 [2, 3, 4, 5, 6, 7, 8]) 1 1,
   .step (.slen 9 3) 2 2,
   .step (.cmp .eq (.reg 9) (.lit 0)) 3 15,
   .step (.cmp .eq (.reg 5) (.lit 0)) 9 4,
   .step (.store 2 (.lit 20) (.lit 0)) 5 15,
   .step (.store 2 (.lit 30) (.lit 0)) 6 15,
   .step (.set 5 (.lit 20)) 7 7,
   .step (.set 10 (.lit 40)) 8 8,
   .jump 10,
   .step (.set 10 (.lit 0)) 10 10,
   .step (.set 11 (.lit 0)) 11 11,
   .step (.set 12 (.lit 0)) 12 12,
   .step (.set 13 (.lit 0)) 13 13,
   .step (.pack 1 [2, 3, 4, 5, 10, 11, 12, 13]) 14 14,
   .ret true,
   .step (.pack 0 [2, 3, 4, 5, 6, 7, 8]) 16 16,
   .ret false]

def args (v : Arena) (s : Cursor) (x : Interval) := #[some (value v s x),none]
def out (v : Arena) (s : Cursor) := #[none,some (image v s)]
def result (v : Arena) (s : Cursor) (x : Interval) := if x.live then args v s x else out v s
abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (v : Arena) (s : Cursor) (m : Memory) (pc : Nat) (t : Bank) :=
  At p pol q 14 pc m t (StructuralKeys.Owned.output true (out v s) m)

def storage (s : Cursor) (xs : Indices) (root : Nat) (u : Bank) :=
  let init := ((u.set 0 none).set 1 none).set 2 xs.slot
  ((init.set 3 (some (.indexed 0 s.cells))).set 4 s.path.slot).set 5 (reg root)
def ready (v : Arena) (s : Cursor) (u : Bank) :=
  (storage s (nodes v) (Vacancy.root (active v)) u).put 10 (Vacancy.top (active v))

theorem pack (body : Body q code 12) (t : Bank) : PC p q pol v s m 10 (ready v s t) := by
  refine At.write (body.site 10) 11 0 rfl (At.write (body.site 11) 12 0 rfl ?_)
  refine At.write (body.site 12) 13 0 rfl ?_
  refine Records.pack (body.site 13) (fields v s) rfl ?_
  exact At.finish (body.site 14) (out v s) rfl ⟨rfl,rfl,rfl⟩

theorem prepare (body : Body q code 12) (fits : v.root < UInt64.size) (enough : sized v) (u : Bank) :
    PC p q pol v s m 3 (storage s v.nodes v.root u) := by
  have k := pack (p:=p) (pol:=pol) (v:=v) (s:=s) (m:=m) body
  refine testZero (body.site 3) fits rfl ?_ ?_
  · intro nil_
    refine At.write (body.site 9) 10 0 rfl ?_
    simp [ready,active,nodes,nil_,Vacancy.top,Vacancy.root] at k
    rw [nil_]
    exact k u
  · intro live_
    have cap := enough live_
    refine Indices.store (body.site 4) v.nodes (i:=20) (j:=0) rfl rfl rfl (by omega) (by decide) ?_
    refine Indices.store (body.site 5) (v.nodes.write 20 0) (i:=30) (j:=0) rfl rfl rfl (by rw [Indices.size_write]; omega) (by decide) ?_
    refine At.write (body.site 6) 5 20 rfl (At.write (body.site 7) 10 40 rfl (At.jump (body.site 8) ?_))
    simp only [ready,active,nodes,if_neg live_,decide_eq_true live_,Vacancy.top,Vacancy.root,↓reduceIte] at k
    exact At.rebase k rfl

end Reuse

end Into

end ViveProofs.Libraries.BTree
