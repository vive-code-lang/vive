-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Scheduled
import Vive.Core.IR.Operands

/-! Reuse the SSA operand traversal for scalar reads. Storage positions,
    ownership changes and scheduled effects retain their exact identities. -/
namespace Vive.Compiler.Correspondence.Frame.Homes
open Core Reference

/-- Keep one instantiation of the traversal across all primitive cases. -/
@[noinline] private def remap (r : Arg → Arg) (op : Op) :=
  op.mapOperands (fun _ i => i) r

/-- Calls and word sequences have separate rules. The coordinates of
    a single or strided byte window are ordinary scalar reads. -/
def mapReads (r : Arg → Arg) (op : Op) : Op :=
  match op with
  | .protocol _ | .bank _ | .host _ | .call .. | .fromWords .. => op
  | _ => remap r op

theorem run_mapReads (arg : ∀ a, readArg s (r a) = readArg s a)
    (int : ∀ a, readInteger s (r a) = readInteger s a) :
    runOp policy s m (mapReads r op) = runOp policy s m op := by
  cases op <;> try rfl
  case scalar dst v =>
    cases v <;> first
    | rfl
    | simp only [mapReads,remap,Operation.mapOperands,Operation.traverse,ScalarOp.traverse,
        Id.run,bind,pure,runOp,scalarResult,arg,int]
  case openWindow w =>
    rcases w with ⟨dst,src,at_,width,series⟩
    cases series <;> simp only [mapReads,remap,Operation.mapOperands,Operation.traverse,Id.run,bind,
      pure,Option.mapM,runOp,readWindowStart,arg]
  case destination o =>
    cases o <;> first
    | rfl
    | simp only [mapReads,remap,Operation.mapOperands,Operation.traverse,Id.run,bind,pure,runOp,destinationOp,arg]
  case object o =>
    cases o <;> first
    | rfl
    | simp only [mapReads,remap,Operation.mapOperands,Operation.traverse,Id.run,bind,pure,runOp,objectOp,arg]
  all_goals simp only [mapReads,remap,Operation.mapOperands,Operation.traverse,Id.run,bind,pure,
    runOp,List.mapM_id,List.map_id',apply_ite (readArg s),arg]

/-- Refusal precedes allocation. Compare the exact kind, destination and
    requested size, or the values of every ordered word. -/
inductive Request where
  | allocate (dst : Nat) (size : Result UInt64)
  | reserve (dst : Nat) (size : Result UInt64)
  | words (dst : Nat) (values : List (Result UInt64))
  | exact (op : Op)

def request (s : Slots) : Op → Request
  | .alloc d n => .allocate d (readArg s n)
  | .reserve d n => .reserve d (readArg s n)
  | .fromWords d xs => .words d (xs.map (readArg s))
  | op => .exact op

def denial (s : Slots) (op : Op) := if Provider.canRefuse op then some (request s op) else none

theorem same_denial (arg : ∀ a, readArg s (r a) = readArg s a) :
    denial s (mapReads r op) = denial s op := by
  cases op <;> try rfl
  case destination op => cases op <;> rfl
  case object op => cases op <;> rfl
  case alloc d a =>
    change some (Request.allocate d (readArg s (r a))) = some (Request.allocate d (readArg s a))
    rw [arg]
  case reserve d a =>
    change some (Request.reserve d (readArg s (r a))) = some (Request.reserve d (readArg s a))
    rw [arg]

end Vive.Compiler.Correspondence.Frame.Homes
