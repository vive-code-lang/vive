-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Mode
import ViveProofs.Libraries.BTree.Relations.Boundary.Model
import ViveProofs.Libraries.BTree.Relations.Merge.Compare
import ViveProofs.Libraries.BTree.Into.Projection.Size

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Strategy

open Relations.Merge (test)

def code (length edge : String) : List Instr :=
  [.step (.set 11 (.lit 0)) 1 1,
   .step (.set 12 (.lit 1)) 2 2,
   .step (.cmp .eq (.reg 2) (.lit 0)) 43 3,
   .step (.cmp .eq (.reg 2) (.lit 3)) 43 4,
   .step (.call length [] [0, 4] []) 5 47,
   .step (.call length [] [1, 5] []) 6 47,
   .step (.cmp .eq (.reg 4) (.lit 0)) 41 7,
   .step (.cmp .eq (.reg 5) (.lit 0)) 38 8,
   .step (.borrow 8 0 ⟨true,[0]⟩) 9 9,
   .step (.borrow 9 1 ⟨true,[0]⟩) 10 10,
   .step (.call edge [] [8, 11, 9, 12, 6] []) 11 45,
   .step (.call edge [] [8, 12, 9, 11, 7] []) 12 45,
   .step (.drop 9) 13 13,
   .step (.drop 8) 14 14,
   .step (.cmp .eq (.reg 6) (.lit 2)) 38 15,
   .step (.cmp .eq (.reg 7) (.lit 0)) 38 16,
   .step (.cmp .eq (.reg 2) (.lit 1)) 23 17,
   .step (.cmp .eq (.reg 6) (.lit 1)) 19 18,
   .step (.cmp .eq (.reg 7) (.lit 1)) 21 29,
   .step (.set 3 (.lit 11)) 20 20,
   .ret true,
   .step (.set 3 (.lit 12)) 22 22,
   .ret true,
   .step (.cmp .eq (.reg 6) (.lit 1)) 25 24,
   .step (.cmp .eq (.reg 7) (.lit 1)) 27 29,
   .step (.set 3 (.lit 8)) 26 26,
   .ret true,
   .step (.set 3 (.lit 9)) 28 28,
   .ret true,
   .step (.bin .shr 10 (.reg 5) (.lit 4)) 30 30,
   .step (.cmp .le (.reg 4) (.reg 10)) 31 33,
   .step (.select .eq 3 (.reg 2) (.lit 1) (.lit 4) (.lit 6)) 32 32,
   .ret true,
   .step (.cmp .eq (.reg 2) (.lit 1)) 34 43,
   .step (.bin .shr 10 (.reg 4) (.lit 4)) 35 35,
   .step (.cmp .le (.reg 5) (.reg 10)) 36 43,
   .step (.set 3 (.lit 5)) 37 37,
   .ret true,
   .step (.cmp .eq (.reg 2) (.lit 2)) 39 41,
   .step (.set 3 (.lit 10)) 40 40,
   .ret true,
   .step (.set 3 (.lit 7)) 42 42,
   .ret true,
   .step (.set 3 (.reg 2)) 44 44,
   .ret true,
   .step (.drop 9) 46 46,
   .step (.drop 8) 47 47,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  length : Target p
  edge : Target p
  body : Body q (code length.name edge.name) 9
  lengthJob : Into.Projection.Size.Layout p length.proc
  edgeJob : Relations.Extrema.Layout p edge.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let length ← target p q 4
  let edge ← target p q 10
  let body ← body? q (code length.name edge.name) 9
  return ⟨length,edge,body.down,
    ← Into.Projection.Size.inspect p length.proc,
    ← Relations.Extrema.inspect p edge.proc key⟩

def args (t : Trees) (k : Kind) (m : Option Mode) :=
  #[Shared.loan t.a,Shared.loan t.b,word k.number,m.map (Value.word ∘ Mode.word)]

def base (t : Trees) (k : Kind) (u : Bank) := (((u.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).put 2 k.number).set 3 none
def sizes (t : Trees) (k : Kind) (u : Bank) := ((base t k u).set 4 (reg t.a.n)).set 5 (reg t.b.n)
def lows (t : Trees) (k : Kind) (a b : UInt64) (u : Bank) := ((sizes t k u).put 6 a).put 7 b

def post (t : Trees) (k : Kind) (m : Memory) : Post :=
  fun ok xs mem => ∃ v, ok = true ∧ xs = args t k (some v) ∧ m=mem ∧ Plan t k v

abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (k : Kind) (pc : Nat) (s : Bank) :=
  At p pol q 13 pc m s (post t k m)

def site : Mode → Nat
  | .merge _ => 43
  | .probe _ => 31
  | .right => 36
  | .done => 41
  | .drain => 39
  | .edge false => 25
  | .edge true => 27
  | .skip false => 19
  | .skip true => 21

private theorem written (end_ : q.code[pc]? = some (.ret true)) (plan : Plan t k mode) (s : Bank) :
    PC p q pol m t k pc ((base t k s).put 3 mode.word) :=
  At.finish end_ (args t k (some mode)) rfl ⟨mode,rfl,rfl,rfl,plan⟩

theorem result (g : Layout p q key) (mode : Mode) (plan : Plan t k mode) (s : Bank) :
    PC p q pol m t k (site mode) (base t k s) := by
  cases plan with
  | together => exact At.write (g.body.site 43) 3 _ rfl (written (g.body.site 44) Plan.together s)
  | leftFound x => exact At.write (g.body.site 31) 3 _ rfl (written (g.body.site 32) (.leftFound x) s)
  | leftMissing x => exact At.write (g.body.site 31) 3 _ rfl (written (g.body.site 32) (.leftMissing x) s)
  | rightFound x => exact At.write (g.body.site 36) 3 _ rfl (written (g.body.site 37) (.rightFound x) s)
  | done x => exact At.write (g.body.site 41) 3 _ rfl (written (g.body.site 42) (.done x) s)
  | edge b x =>
    cases b
    · exact At.write (g.body.site 25) 3 8 rfl (written (g.body.site 26) (.edge false x) s)
    · exact At.write (g.body.site 27) 3 9 rfl (written (g.body.site 28) (.edge true x) s)
  | drain x => exact At.write (g.body.site 39) 3 _ rfl (written (g.body.site 40) (.drain x) s)
  | skip b x =>
    cases b
    · exact At.write (g.body.site 19) 3 11 rfl (written (g.body.site 20) (.skip false x) s)
    · exact At.write (g.body.site 21) 3 12 rfl (written (g.body.site 22) (.skip true x) s)

theorem same (g : Layout p q key) (t : Trees) (k : Kind) (s : Bank) :
    PC p q pol m t k 43 (base t k s) := result g (.merge k) .together s

theorem apart (g : Layout p q key) (f : Filtering) (none_ : t.holds false 0 0) (s : Bank) :
    PC p q pol m t f.kind 38 (base t f.kind s) := by
  have h := result (pol:=pol) (m:=m) g f.apart (f.separated none_) s
  cases f
  · exact test (g.body.site 38) false rfl h
  · exact test (g.body.site 38) true rfl h

end Strategy

end Algebra

end ViveProofs.Libraries.BTree
