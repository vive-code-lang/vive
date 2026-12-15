-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ReferenceFacts
import Vive.Core.Reference.Primitive.Frame
import Vive.Core.Reference.Provider.Scheduled
import Vive.Core.IR.Operands.Laws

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
  | .protocol _ | .bank _ | .call .. | .fromWords .. => op
  | _ => remap r op

theorem run_mapReads (arg : ∀ a, readArg s (r a) = readArg s a)
    (int : ∀ a, readInteger s (r a) = readInteger s a) :
    runOp policy s m (mapReads r op) = runOp policy s m op := by
  cases op <;> try rfl
  case host h =>
    cases h <;> try rfl
    case table => simp [mapReads,remap,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id]
    exact host_get_same rfl (arg _)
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
  case' fillRange _ first _ _ => cases first
  all_goals simp only [mapReads,remap,Operation.mapOperands,Operation.traverse,Id.run,bind,pure,
    runOp,projectWindow,Option.mapM,List.mapM_id,List.map_id',apply_ite (readArg s),arg]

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
  case host op => cases op <;> rfl
  case destination op => cases op <;> rfl
  case object op => cases op <;> rfl
  case alloc d a =>
    change some (Request.allocate d (readArg s (r a))) = some (Request.allocate d (readArg s a))
    rw [arg]
  case reserve d a =>
    change some (Request.reserve d (readArg s (r a))) = some (Request.reserve d (readArg s a))
    rw [arg]

private def scalar (f : Nat → Nat) (x : ScalarInstr) := x.traverse (m := Id) f id

/-- These operations read values. No owning, address or destination
    operand is eligible for such a substitution. -/
def mapScalars (f : Nat → Nat) : Op → Op
  | .scalar d op => .scalar d (scalar f op)
  | .object (.write dst i src shape) => .object (.write dst i (f src) shape)
  | .boolEq a b => .boolEq (f a) (f b)
  | .len d i => .len d (f i)
  | .capacity d i => .capacity d (f i)
  | .host (.field d i name field index) => .host (.field d (f i) name field index)
  | .host (.get d i index) => .host (.get d (f i) index)
  | .host (.textEq a b) => .host (.textEq (f a) (f b))
  | op => op

private theorem passed (r : Result α) (k : α → Result β) :
    (r >>= k).toOption = r.toOption.bind (fun x => (k x).toOption) := by cases r <;> rfl

/-- An ill-typed float read names its physical slot in the error text.
    Compare successful reads, including the precision and all bits. -/
private theorem bits (h : liveAt s i = liveAt s j) :
    (readFloat s p i).toOption = (readFloat s p j).toOption := by
  unfold readFloat
  rw [h]
  cases liveAt s j with
  | error => rfl
  | ok v =>
    cases v <;> first | rfl | simp only [bind,Except.bind]; split <;> rfl

private theorem scalar_values (same : ∀ i, liveAt s (f i) = liveAt s i) :
    (scalarResult s (scalar f x)).toOption = (scalarResult s x).toOption := by
  have fp (p : IEEE.Precision) (i : Nat) := bits (p := p) (same i)
  have place i path := readPlace_same (path := path) (same i)
  cases x <;> try rfl
  all_goals simp only [scalar,ScalarOp.traverse,Id.run,id_eq,
    scalarResult,readArg,variantAt,passed,fp,same,place]

theorem run_mapScalars (same : ∀ i, liveAt s (f i) = liveAt s i) :
    (runOp policy s m (mapScalars f op)).toOption = (runOp policy s m op).toOption := by
  unfold mapScalars
  split
  · simp only [runOp,passed,scalar_values same]
  · simp only [runOp,objectOp,same]
  · simp only [runOp,readArg,same]
  · simp only [runOp,readLength_congr (same _)]
  · simp only [runOp,readBuffer,same]
  · rw [host_field_same (same _)]
  · rw [host_get_same (same _) rfl]
  · rw [textEq_same (same _) (same _)]
  · rfl

theorem scalar_denial : denial s (mapScalars f op) = denial s op := by
  unfold mapScalars
  split <;> rfl

end Vive.Compiler.Correspondence.Frame.Homes
