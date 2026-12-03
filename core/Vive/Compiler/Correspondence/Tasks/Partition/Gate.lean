-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Partition.Prepared
import Vive.Compiler.Correspondence.Tasks.Partition.Guard
import Vive.Core.Reference.Interleaving.Running
import Vive.Core.Reference.Interleaving.Execute

namespace Vive.Compiler.Correspondence.Tasks.Partition
open Core Reference

open Interleaving (Body plainCut noGrants)
open Scheduler (Activation World)

/-- The actual partition helper and its following fallible join,
    resolved in one checked program. These generated workers use
    ordinary calls with an empty service-grant cut. -/
structure Gate (p : Checked) (q : CheckedProc) (forward : Bool) (n : Nat) where
  target : String
  helper : Certificate q target forward n
  dispatch : Body p target
  cut : Capabilities.callCut q 3 dispatch.proc.decl = plainCut
  site : Parallel.Site
  found : Parallel.site dispatch.proc 0 = .ok site
  fallible : dispatch.proc.decl.body[0]!.totalFork = false
  next : Body p site.left.name
  child : Body p site.right.name
  split : Capabilities.forkCut dispatch.proc site next.proc.decl child.proc.decl = plainCut

private def ordinary (p : Checked) (name : String) : Result (Body p name) :=
  match eq : Machine.findProc p name with
  | .error why => .error why
  | .ok q => if h : q.decl.nativeLeaf.isSome = false then .ok ⟨q,eq,h⟩ else .error s!"'{name}' needs a provider"

def gate [DecidableEq Instr] (p : Checked) (q : CheckedProc) (forward : Bool) (n : Nat) :
    Result (Gate p q forward n) := do
  let some (.step (.call name _ _ _) _ _) := (q.code[3]? : Option Instr) | throw "expected call to window dispatcher"
  let some h := certify? q name forward n | throw "unsupported partition preflight"
  let dst ← ordinary p name
  match found : Parallel.site dst.proc 0 with
  | .error why => throw why
  | .ok site =>
    let l ← ordinary p site.left.name
    let r ← ordinary p site.right.name
    if ok : Capabilities.callCut q 3 dst.proc.decl = plainCut ∧ dst.proc.decl.body[0]!.totalFork = false ∧
        Capabilities.forkCut dst.proc site l.proc.decl r.proc.decl = plainCut then
      return ⟨name,h.down,dst,ok.1,site,found,ok.2.1,l,r,ok.2.2⟩
    throw "expected fallible window dispatch with plain grants"

def original (q : CheckedProc) (args : Slots) (stack : List Machine.Continuation)
    (banks : Array System.Row) (saved : List Scheduler.Saved) : Activation :=
  ⟨Machine.frame q args,stack,noGrants,banks,saved⟩

/-- A valid compiled helper enters its following join with the exact
    two views after four actual visits. The saved caller retains both
    original descriptors for restoration on either ordinary return. -/
theorem Gate.enter (g : Gate p q dir rest.size) (wide : parent.length < UInt64.size) (valid : pivot ≤ parent.length) :
    let a := original q (supplied parent pivot.toUInt64 rest) stack banks saved
    ∃ d w k, Interleaving.Schedule.run p cfg policy (.active a) world [i,j,m,n] = .ok (.active d,w) ∧
      w.memory = world.memory ∧ d.frame = Machine.frame g.dispatch.proc (sent dir parent pivot rest) ∧
      d.held = noGrants ∧ d.stack = k :: stack ∧ k.parents = [(1,parent),(0,parent)] := by
  let a := original q (supplied parent pivot.toUInt64 rest) stack banks saved
  have frame : position a 0 (begin_ parent pivot.toUInt64 rest) = a := by
    simp [position,a,original,Machine.frame,own_slots g.helper.vacant]
  have prefix_ := preflight (i := i) (j := j) (k := m) (a := a) (w := world) (p := p) (cfg := cfg)
    (policy := policy) g.helper wide valid
  rw [frame] at prefix_
  obtain ⟨_,v,enter,mem⟩ := Interleaving.enterCall (cfg := cfg) (policy := policy) (w := world)
    (banks := banks) (saved := saved) (stack := stack)
    (g.helper.site 3) (prepared (forward := dir) (rest := rest) wide valid) g.dispatch.found g.dispatch.plain g.cut
  dsimp only
  rw [show [i,j,m,n] = [i,j,m] ++ [n] from rfl,Interleaving.Schedule.run_append,prefix_]
  simp only [bind,Except.bind,Interleaving.Schedule.run,Scheduler.step,Scheduler.visit]
  change Scheduler.active p cfg policy (position a 3 (splitAt parent pivot.toUInt64 rest)) world = _ at enter
  rw [enter]
  exact ⟨_,v,_,rfl,mem,rfl,rfl,rfl,rfl⟩

end Vive.Compiler.Correspondence.Tasks.Partition
