-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Model.Outcome
import ViveProofs.Libraries.Resident.Cached.Planner
import ViveProofs.Libraries.Resident.Cached.Project.Worker
import ViveProofs.Libraries.Resident.Cached.Settle.Worker
import ViveProofs.Libraries.Resident.Cached.Installing.Worker

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Worker

inductive Cleanup (p : Checked) : Bool → Type where
  | discard : Cleanup p false
  | settle (t : Target p) (impl : Settle.Layout p t.proc) : Cleanup p true

def Cleanup.read (p : Checked) (q : CheckedProc) : (active : Bool) → Option (Cleanup p active)
  | false => some .discard
  | true => do
    let t ← target p q 8
    return .settle t (← Settle.inspect p t.proc)

def Cleanup.resolves (policy : Value) (pol : RunPolicy) (h : Hooks) : Cleanup p mode → Prop
  | .discard => True
  | .settle _ impl => Settle.Instance p impl.method_.proc pol policy h.projection h.settle

def locals (mode : Bool) := if mode then 8 else 6
def slot (mode : Bool) := if mode then 10 else 8
def snapshot (mode : Bool) := if mode then 11 else 9
def reject (mode : Bool) := if mode then 17 else 14
def close (mode : Bool) := if mode then 16 else 13

def Cleanup.ready : Cleanup p mode → Instr
  | .discard => .step (.drop 7) 9 9
  | .settle t _ => .step (.call t.name [] [7,3] []) 9 18

def Cleanup.tail : Cleanup p mode → List Instr
  | .discard =>
    [.step (.drop 6) 12 12, .step (.drop 7) 13 13, .step (.drop 4) 14 14,
     .ret false, .step (.drop 7) 16 16, .ret false]
  | .settle t impl =>
    [.step (.drop 4) 12 12, .step (.unpack 6 [8,9]) 13 13, .step (.drop 9) 14 14,
     .step (.call impl.method_.name [] [3,8] []) 15 15, .step (.call t.name [] [7,3] []) 17 17,
     .step (.drop 4) 17 17, .ret false, .step (.drop 10) 19 19, .ret false]

def code (project plan install : String) (cleanup : Cleanup p mode) :=
  [.step (.set (snapshot mode) (.reg 2)) 1 1,
   .step (.cmp .lt (.lit 1) (.reg 2)) 2 10,
   .step (.openSlice 4 0 (.reg 1) (.reg 2)) 3 (reject mode),
   .step (.init 7 (.reg 2)) 4 (close mode),
   .step (.call project [] [4,3,7,snapshot mode,5,6] []) 5 11,
   .step (.drop 4) 6 6,
   .step (.cmp .eq (.reg 5) (.lit 1)) 7 15,
   .step (.call plan [] [7,slot mode] []) 8 15,
   cleanup.ready,
   .step (.call install [] [0,1,2,slot mode] []) 10 (reject mode),
   .ret true] ++ cleanup.tail

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) (mode : Bool) where
  project : Target p
  plan : Target p
  install : Target p
  cleanup : Cleanup p mode
  body : Body q (code project.name plan.name install.name cleanup) (locals mode)
  collect : Project.Layout p project.proc
  compute : Planner.Layout p plan.proc projection
  apply_ : Installing.Layout p install.proc

def inspect (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) (mode : Bool) :
    Option (Layout p q projection mode) := do
  let a ← target p q 4
  let b ← target p q 7
  let c ← target p q 9
  let f ← Cleanup.read p q mode
  let body ← body? q (code a.name b.name c.name f) (locals mode)
  return ⟨a,b,c,f,body.down,← Project.inspect p a.proc,← Planner.inspect p b.proc projection,
    ← Installing.inspect p c.proc⟩

structure Methods (hooks : Hooks) (g : Layout p q hooks.projection mode) (pol : RunPolicy) (w : Window) : Prop where
  project : Project.Instance p g.collect.method_.proc pol w hooks.method_
  settle : g.cleanup.resolves w.policy pol hooks

end Worker

end ViveProofs.Libraries.Resident.Cached
