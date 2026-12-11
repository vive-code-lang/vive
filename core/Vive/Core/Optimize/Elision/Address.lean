-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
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

def addressBodies (lookup : CallFrame.Bodies) : CallFrame.Bodies :=
  fun name => (lookup name).map (·.map addressInstr)

def addressKept (plan : CallFrame.Plan) (i : Nat) (ok : Bool) (op : Op) :=
  CallFrame.keeps plan i ok (addressOp op)

structure Frames where
  retained : InputPlan
  payload : Thunk CallFrame.Plan

def Frames.opaque : Frames := ⟨{},Thunk.mk fun _ => {}⟩

def Frames.prepare (lookup : CallFrame.Bodies) (inputs : InputPlan) (p : CheckedProc) : Frames :=
  ⟨inputs,Thunk.mk fun _ =>
    let missing := p.code.toList.flatMap fun
      | .step (.call name _ args _) .. =>
        let changed := inputs.writes name args
        Analysis.Indexed.filterMap args fun pos slot => if changed.contains slot then some (name,pos) else none
      | _ => []
    CallFrame.inferFrom (addressBodies lookup) missing⟩

def writes (inputs : Frames) (op : Op) (ok : Bool) : Option (List Nat) :=
  match op with
  | .call name _ args _ => some ((inputs.retained.writes name args).filter
      fun i => !addressKept inputs.payload.get i ok op)
  | .store .. | .choice => some []
  | .bank (.copy d ..) => some [d]
  | _ => ScalarInputs.written ok op

end Vive.Core.Optimizer.Elision
