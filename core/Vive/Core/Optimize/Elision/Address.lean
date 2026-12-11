-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Analysis.NameIndex.Group
import Vive.Core.DeferredIndex
import Vive.Core.Optimize.Inputs
import Vive.Core.CallFrame.Model

/-! Track changes to the words and extents used by indexed accesses. -/
namespace Vive.Core.Optimizer.Elision

/-- A payload store cannot change an address observation. Other instructions
    use the same per-exit frame solver as whole-value preservation. -/
def addressOp : Op → Op
  | .store _ i v => .cmp .eq i v
  | op => op

def addressInstr : Instr → Instr
  | .step op yes no => .step (addressOp op) yes no
  | instr => instr

/-- Keep the original frame if the address projection would change nothing. -/
@[inline] def addressCode (code : Array Instr) :=
  if code.any (· matches .step (.store ..) ..) then code.map addressInstr else code

def addressBodies (lookup : CallFrame.Bodies) : CallFrame.Bodies :=
  fun name => (lookup name).map addressCode

def addressKept (plan : CallFrame.Plan) (i : Nat) (ok : Bool) (op : Op) :=
  CallFrame.keeps plan i ok (addressOp op)

structure Frames where
  retained : InputPlan
  payload : String → CallFrame.Plan

def Frames.opaque : Frames := ⟨{},fun _ => {}⟩

/-- Request every position of an actual whose whole input may change. -/
def Frames.requests (inputs : InputPlan) (p : CheckedProc) : List CallFrame.Formal :=
  CallFrame.forwardsWith p.code (fun name args => Std.HashSet.ofList (inputs.writes name args)) (·.contains ·)

/-- Share the requested positions of each direct callee. Solving a group
    follows its forwarding edges, including recursive dependencies. -/
def Frames.infer (lookup : CallFrame.Bodies) (inputs : InputPlan)
    (request : Unit → List CallFrame.Formal) : Frames :=
  let plans := deferredIndex fun _ =>
    Analysis.NameIndex.group Prod.fst (request ()) (CallFrame.inferFrom (addressBodies lookup))
  ⟨inputs,fun name => plans.get.get name⟩

def Frames.prepare (lookup : CallFrame.Bodies) (inputs : InputPlan) (p : CheckedProc) : Frames :=
  Frames.infer lookup inputs fun _ => Frames.requests inputs p

/-- Index the actuals with at least one unprotected formal position.
    A retained alias cannot hide a replacement through another position. -/
def unprotectedActuals (plan : CallFrame.Plan) (name : String) (args : List Nat)
    (windows : List CallWindow) (ok : Bool) : Std.HashSet Nat :=
  let ranged := Std.HashSet.ofList (windows.map (·.position))
  .ofList <| Analysis.Indexed.filterMap args fun formal actual =>
    if plan.contains (name,formal,ok) && !ranged.contains formal then none else some actual

def Frames.callWrites (inputs : Frames) (name : String) (args : List Nat)
    (windows : List CallWindow) (ok : Bool) : List Nat :=
  let changed := inputs.retained.writes name args
  if changed.isEmpty then changed else
  let plan := inputs.payload name
  if plan.isEmpty then changed else
  match changed with
  | [i] => if addressKept plan i ok (.call name [] args windows) then [] else [i]
  | _ =>
    let blocked := unprotectedActuals plan name args windows ok
    changed.filter blocked.contains

def writes (inputs : Frames) (op : Op) (ok : Bool) : Option (List Nat) :=
  match op with
  | .call name _ args ws => some (inputs.callWrites name args ws ok)
  | .store .. | .choice => some []
  | .bank (.copy d ..) => some [d]
  -- Keep a local loan as a boundary for indexed access optimization.
  -- Carrying bounds across it can duplicate a lookup loop to guard a span.
  | .borrow _ _ ⟨false,_⟩ => none
  | _ => ScalarInputs.written ok op

end Vive.Core.Optimizer.Elision
