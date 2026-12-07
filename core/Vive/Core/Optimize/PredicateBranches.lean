-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.LiteralBranches
import Vive.Core.SSA.Build

/-! A selected pair of constants can become control flow when its
    only use is a comparison, including across an inlined return. -/
namespace Vive.Core.PredicateBranches

structure Test where
  cmp : Cmp
  other : Arg
  left : Bool

def Test.op (t : Test) (d : Nat) : Op :=
  if t.left then .cmp t.cmp (.reg d) t.other else .cmp t.cmp t.other (.reg d)

def Test.eval (t : Test) (selected other : UInt64) : Bool :=
  if t.left then t.cmp.eval selected other else t.cmp.eval other selected

structure Consumer (p : CheckedProc) (next dst : Nat) where
  site : Nat
  path : LiteralBranches.Hop p next site
  test : Test
  yes : Nat
  no : Nat
  reads : p.code[site]? = some (.step (test.op dst) yes no)

def Consumer.target (c : Consumer p next dst) (v operand : UInt64) : Nat :=
  if c.test.eval v operand then c.yes else c.no

def consumer? (p : CheckedProc) (next dst : Nat) : Option (Consumer p next dst) := do
  let ⟨site,hop⟩ := LiteralBranches.joinPoint p next
  match ins : p.code[site]? with
  | some (.step (.cmp cmp a b) y n) =>
    if h : a = .reg dst then return ⟨site,hop,⟨cmp,b,true⟩,y,n,by simpa [Test.op,h] using ins⟩
    if h : b = .reg dst then return ⟨site,hop,⟨cmp,a,false⟩,y,n,by simpa [Test.op,h] using ins⟩
    none
  | _ => none

-- Count definitions and reads, including indirect uses of a home.
private def references (p : CheckedProc) : Array Nat := Id.run do
  let mut counts := Array.replicate p.decl.slots.length 0
  for slot in p.decl.slots do
    if let some (parent,_) := slot.placeHome then counts := counts.modify parent (·+1)
  for ins in p.code do
    if let .step op .. := ins then
      counts := op.foldOperands counts (fun a _ i => a.modify i (·+1)) fun a arg =>
        match arg with | .reg i => a.modify i (·+1) | .lit _ => a
  return counts

private def incoming (p : CheckedProc) : Array Nat :=
  p.code.foldl (init := (Array.replicate p.code.size 0).modify 0 (·+1)) fun counts ins =>
    ins.successors.foldl (fun a i => a.modify i (·+1)) counts

structure Branch where
  pc : Nat
  op : Op
  yes : Nat
  no : Nat

private def proposals (p : CheckedProc) : List Branch := Id.run do
  let formals := p.decl.args.length
  let mut choices := []
  for h : pc in [:p.code.size] do
    let .step (.select cmp d x y (.lit t) (.lit n)) next _ := p.code[pc] | continue
    if d < formals then continue
    let some use := consumer? p next d | continue
    let .lit v := use.test.other | continue
    let branch : Branch := ⟨pc,.cmp cmp x y,use.target t v,use.target n v⟩
    choices := (next,use.site,d,branch) :: choices
  if choices.isEmpty then return []
  let slots := p.decl.slots.toArray
  let uses := references p
  let edges := incoming p
  return choices.filterMap fun (next,site,d,branch) =>
    -- The result is local to the two instructions. No later edge can
    -- return to the test without evaluating the producer again.
    if slots[d]!.placeHome.isNone && uses[d]! == 2 && edges[next]! == 1 && edges[site]! == 1 then
      some branch
    else none

def install (code : Array Instr) (branches : List Branch) : Array Instr :=
  branches.foldl (fun rows b => rows.set! b.pc (.step b.op b.yes b.no)) code

def lower (p : CheckedProc) (retained : String → List Nat) : CheckedProc :=
  let branches := proposals p
  if branches.isEmpty then p else p.withCode (install p.code branches) retained

end Vive.Core.PredicateBranches
