-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Mode
import ViveProofs.Libraries.BTree.Relations.Boundary.Model
import ViveProofs.Libraries.BTree.Relations.Merge.Compare

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Strategy

open Relations.Merge (test)

def code (edge : String) : List Instr :=
  [.step (.set 13 (.lit 0)) 1 1,
   .step (.set 14 (.lit 1)) 2 2,
   .step (.cmp .eq (.reg 4) (.lit 0)) 4 3,
   .step (.cmp .eq (.reg 4) (.lit 3)) 4 6,
   .step (.set 5 (.reg 4)) 5 5,
   .ret true,
   .step (.cmp .eq (.reg 2) (.lit 0)) 7 9,
   .step (.set 5 (.lit 7)) 8 8,
   .ret true,
   .step (.select .eq 6 (.reg 4) (.lit 2) (.lit 10) (.lit 7)) 10 10,
   .step (.cmp .eq (.reg 3) (.lit 0)) 11 13,
   .step (.set 5 (.reg 6)) 12 12,
   .ret true,
   .step (.borrow 7 0 ⟨true,[0]⟩) 14 14,
   .step (.borrow 8 1 ⟨true,[0]⟩) 15 15,
   .step (.call edge [] [7, 13, 8, 14, 9] []) 16 39,
   .step (.call edge [] [7, 14, 8, 13, 10] []) 40 41,
   .step (.cmp .eq (.reg 9) (.lit 2)) 19 18,
   .step (.cmp .eq (.reg 10) (.lit 0)) 19 21,
   .step (.set 5 (.reg 6)) 20 20,
   .ret true,
   .step (.cmp .eq (.reg 9) (.lit 1)) 22 24,
   .step (.select .eq 5 (.reg 4) (.lit 1) (.lit 8) (.lit 11)) 23 23,
   .ret true,
   .step (.cmp .eq (.reg 10) (.lit 1)) 25 27,
   .step (.select .eq 5 (.reg 4) (.lit 1) (.lit 9) (.lit 12)) 26 26,
   .ret true,
   .step (.bin .shr 11 (.reg 3) (.lit 4)) 28 28,
   .step (.cmp .le (.reg 2) (.reg 11)) 29 31,
   .step (.select .eq 5 (.reg 4) (.lit 1) (.lit 4) (.lit 6)) 30 30,
   .ret true,
   .step (.cmp .eq (.reg 4) (.lit 1)) 32 36,
   .step (.bin .shr 12 (.reg 2) (.lit 4)) 33 33,
   .step (.cmp .le (.reg 3) (.reg 12)) 34 36,
   .step (.set 5 (.lit 5)) 35 35,
   .ret true,
   .step (.set 5 (.reg 4)) 37 37,
   .ret true,
   .ret false,
   .step (.endLoans [7, 8]) 38 38,
   .step (.endLoans [7, 8]) 17 17,
   .step (.endLoans [7, 8]) 38 38]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 9 (fun q => Relations.Extrema.Layout p q key)

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) :=
  delegate p q 15 code 9 (fun q => Relations.Extrema.inspect p q key)

def args (t : Trees) (k : Kind) (m : Option Mode) :=
  #[Shared.loan t.a,Shared.loan t.b,reg t.a.n,reg t.b.n,word k.number,m.map (Value.word ∘ Mode.word)]

def base (t : Trees) (k : Kind) (u : Bank) :=
  (((((u.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 (reg t.a.n)).set 3 (reg t.b.n)).put 4 k.number).set 5 none

def separated (t : Trees) (f : Filtering) (u : Bank) := (base t f.kind u).put 6 f.apart.word

def post (t : Trees) (k : Kind) (m : Memory) : Post :=
  fun ok xs mem => ∃ v, ok = true ∧ xs = args t k (some v) ∧ m=mem ∧ Plan t k v

abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (k : Kind) (pc : Nat) (s : Bank) :=
  At p pol q 15 pc m s (post t k m)

theorem written (end_ : q.code[pc]? = some (.ret true)) (plan : Plan t k mode) (s : Bank) :
    PC p q pol m t k pc ((base t k s).put 5 mode.word) :=
  At.finish end_ (args t k (some mode)) rfl ⟨mode,rfl,rfl,rfl,plan⟩

theorem same (step : q.code[pc]? = some (.step (.set 5 (.reg 4)) y y))
    (done_ : q.code[y]? = some (.ret true)) (s : Bank) : PC p q pol m t k pc (base t k s) :=
  At.set step k.number rfl (written done_ Plan.together s)

theorem apart (step : q.code[pc]? = some (.step (.set 5 (.reg 6)) y y))
    (done_ : q.code[y]? = some (.ret true)) (f : Filtering) (none_ : t.holds false 0 0) (s : Bank) :
    PC p q pol m t f.kind pc (separated t f s) := by
  refine At.set step f.apart.word rfl ?_
  exact At.rebase (written done_ (f.separated none_)) rfl

end Strategy

end Algebra

end ViveProofs.Libraries.BTree
