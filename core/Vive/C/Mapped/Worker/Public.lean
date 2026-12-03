-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Call
import Vive.C.Mapped.Worker.Execution

/-! Invoke the selected function in the same translation unit. The
caller's data resides in borrowed storage. Only the result words of
a successful return are published to caller objects or a struct. -/
namespace Vive.C.Mapped
open Body (Cells Space)
open Scalar (TupleResult Store TupleAdapter)

def Wrapper.arity (w : Wrapper) := w.head.inputs.length
def Wrapper.count (w : Wrapper) := w.head.outputs.length
def Wrapper.cells (w : Wrapper) (h : Heap) : Cells := fun i =>
  w.head.inputs[i]?.map (Body.datum ∘ Input.value h)

def Kind.storage : Kind → Body.CType
  | .word => .word
  | .flag => .flag
  | .record p => .object p.ctype
  | .sequence _ => .sequence
  | .bytes _ => .text

def Wrapper.mode (w : Wrapper) (f : Body.Function) :=
  w.call.actuals.map Scalar.Actual.pointer = f.params.map Body.Variable.pointer ∧
  w.head.inputs.map (Kind.storage ∘ Input.kind) ++ List.replicate w.count .word = f.params.map Body.Variable.ty

instance : Decidable (Wrapper.mode w f) := by unfold Wrapper.mode; infer_instance

/-- The continuing tuple observation exposes scalar cells of the
current frame. The full worker state also carries descriptors. -/
def Body.scalars (cells : Cells) : Store := fun i =>
  match cells i with
  | some (.word w) => some ⟨.u64,some w.toNat,true⟩
  | some (.flag flag) => some ⟨.int,some (if flag then 1 else 0),true⟩
  | _ => none

def Body.field (cells : Cells) (i : Nat) : Option Int :=
  (word cells (.reg i)).map (fun w => (w.toNat : Int))

def Body.fields (s : Cells) (n k : Nat) :=
  (List.range k).mapM (fun i => field s (n+i))

def Wrapper.observe (w : Wrapper) (h : Heap) (caller : Store) : Body.State → TupleResult
  | .undefined => .undefined
  | .running _ x _ => .running ⟨x.label,Body.scalars x.cells⟩
  | .returned b cells =>
    if w.call.status.accepts (if b then 1 else 0) then
      match Body.fields cells w.arity w.count with
      | none => .undefined
      | some fields => TupleAdapter.publish w.byValue (w.destinations h) caller fields
    else w.refusal caller

def Wrapper.runBody (w : Wrapper) (texts : List String) (rt : Views.Helpers) (h : Heap) (mem : Space)
    (caller : Store) (fuel : Nat) : TupleResult :=
  match evaluate w.footprints rt h w.checks.sequence with
  | none => .undefined
  | some false => w.refusal caller
  | some true => w.observe h caller (Body.invoke mem texts w.call.target (w.cells h) fuel)

end Vive.C.Mapped
