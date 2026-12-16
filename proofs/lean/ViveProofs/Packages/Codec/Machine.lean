-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Graph
import Vive.Core.Reference.InstructionStep

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson)
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

open Reference Reference.Machine
namespace Execution

def current (f : Frame) : Frame := {f with proc := worker f.proc}
def saved (k : Continuation) : Continuation := {k with caller := current k.caller}
def next : Next → Next
  | .stop out mem => .stop out mem
  | .next f stack mem => .next (current f) (stack.map saved) mem

theorem lookup (p : Checked) (n : String) : findProc (graph p) n = (findProc p n).map worker := by
  unfold findProc; rw [declarations]; cases p.findProc? n <;> rfl

theorem entry (q : CheckedProc) (args : Slots) : frame (worker q) args = current (frame q args) := rfl

theorem site (f : Frame) : (current f).proc.code[(current f).pc]? = f.proc.code[f.pc]? := rfl
private theorem location (f : Frame) :
    ((current f).proc.decl.body[(current f).pc]?.map (·.location)) = f.proc.decl.body[f.pc]?.map (·.location) := by
  simp only [current,worker,procedure,Array.getElem?_map]; cases f.proc.decl.body[f.pc]? <;> rfl

private theorem ordered (f : Frame) : (current f).unwinding.slots = f.unwinding.slots := by
  simp only [Frame.unwinding,current,CheckedProc.prioritiesAt,CheckedProc.priorityGroupsAt,worker,procedure,Array.getElem?_map]
  cases f.proc.decl.body[f.pc]? <;> rfl

theorem advance_image (p : Checked) (policy : RunPolicy) (f : Frame) (ks : List Continuation) (m : Memory) :
    advance (graph p) policy (current f) (ks.map saved) m = (advance p policy f ks m).map next := by
  cases i : f.proc.code[f.pc]? with
  | none => simp only [advance,site,i]; rfl
  | some instr =>
    cases instr with
    | fault =>
      simp only [advance,site,i,location,List.foldl_map,saved,Continuation.unwinding,ordered]
      rfl
    | jump n => simp only [advance,site,i]; rfl
    | ret ok => simp only [advance,site,i]; cases ks <;> rfl
    | step op y z =>
      rcases call_or_primitive op with ⟨n,ts,args,ws,rfl⟩ | ordinary
      · simp only [advance,site,i,lookup,show (current f).slots = f.slots from rfl]
        cases prepareCall f.slots args ws with
        | error => rfl
        | ok input =>
          cases input with
          | none => rfl
          | some vs =>
            cases vs
            cases findProc p n with
            | error => rfl
            | ok q =>
              simp only [Except.map,bind,Except.bind,show (worker q).decl.nativeLeaf = q.decl.nativeLeaf from rfl]
              split <;> rfl
      · rw [advance_primitive ((site f).trans i) ordinary, advance_primitive i ordinary,
          show (current f).slots = f.slots from rfl]
        cases runOp policy f.slots m op <;> rfl

theorem exec_image (p : Checked) (policy : RunPolicy) (fuel : Nat) (f : Frame) (ks : List Continuation) (m : Memory) :
    exec (graph p) policy fuel (current f) (ks.map saved) m = exec p policy fuel f ks m := by
  induction fuel generalizing f ks m with
  | zero => rfl
  | succ fuel ih =>
    rw [exec,exec,advance_image]
    cases advance p policy f ks m with
    | error => rfl
    | ok x => cases x with
      | stop => rfl
      | next => exact ih _ _ _

end Execution

end ViveProofs.Packages.Codec
