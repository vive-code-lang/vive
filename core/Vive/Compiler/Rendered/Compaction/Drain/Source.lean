-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.VectorDrain.Open
import Vive.Core.Reference.Library.VectorDrain.Close
import Vive.Core.Reference.Library.VectorInto.View
import Vive.Core.Typing.Operands

/-! A range operation fixes its element type. A drain operation also
fixes the nominal type of its compaction cursor's wrapper. -/
namespace Vive.Compiler.Rendered.Compaction.Drain
open Core Reference.Library

inductive Kind where
  | reverse | rotate | begin_ | pop (back : Bool) | count | view | finish | close | discard
  deriving DecidableEq,Repr

def Kind.named? : String → Option Kind
  | "vector_reverse" => some .reverse
  | "vector_rotate" => some .rotate
  | "vector_drain" => some .begin_
  | "vector_drain_next" => some (.pop false)
  | "vector_drain_next_back" => some (.pop true)
  | "vector_drain_len" => some .count
  | "vector_drain_slice" => some .view
  | "vector_drain_finish_empty" => some .finish
  | "vector_drain_close" => some .close
  | "vector_drain_discard" => some .discard
  | _ => none

def Kind.range : Kind → Bool | .reverse | .rotate => true | _ => false

structure Types where
  element : Ty
  record : Option Ty
  deriving DecidableEq

def parameters (e w : Ty) : Kind → List (Ty × Bool)
  | .reverse => [(.buf e,true),(.word,true),(.word,true)]
  | .rotate => [(.buf e,true),(.word,true),(.word,true),(.word,true)]
  | .begin_ => [(.buf e,true),(.word,true),(.word,true),(w,false)]
  | .pop _ => [(w,true),(e,false)]
  | .count => [(.ref w,true),(.word,false)]
  | .view => [(.ref w,true),(.slice e,false)]
  | .finish | .close => [(w,true),(.buf e,false)]
  | .discard => [(w,true)]

def variables (e : Ty) : Kind → List Ty
  | .reverse => [.word,.word,.word]
  | .rotate => [.word]
  | .begin_ => [.compact e,.word,.word,.word]
  | .pop _ => [.compact e]
  | .count | .view => [.ref (.compact e)]
  | .finish => [.compact e,.word]
  | .close => [e]
  | .discard => [.buf e]

def fields (g : Checked) (q : CheckedProc) (e : Ty) (k : Kind) : Option Ty → Prop
  | none => k.range = true
  | some w =>
    let f := (Typing.env g q.decl default).fields
    k.range = false ∧ f w = some [.compact e]

instance : Decidable (fields g q e k w) := by unfold fields; split <;> infer_instance

def Frame (g : Checked) (q : CheckedProc) (t : Types) (k : Kind) :=
  let w := t.record.getD .word
  Kind.named? q.decl.sourceName = some k ∧ fields g q t.element k t.record ∧
    q.decl.args.map (fun v => (v.ty,v.live)) = parameters t.element w k ∧ q.decl.locals.map (·.ty) = variables t.element k

instance : Decidable (Frame g q t k) := by unfold Frame; infer_instance

def Types.read (g : Checked) (q : CheckedProc) (k : Kind) : Option Types := do
  if k.range then
    let .buf e := (← q.decl.args.head?).ty | none
    return ⟨e,none⟩
  let f := (Typing.env g q.decl default).fields
  let slot := if k = .begin_ then 3 else 0
  let outer := (← q.decl.args[slot]?).ty.referent
  let [.compact e] ← f outer | none
  return ⟨e,some outer⟩

def Meaning (g : Checked) (q : CheckedProc) : Kind → Type
  | .reverse => PLift (Rearrange.Reverse.Certificate q)
  | .rotate => Rearrange.Rotate.Certificate g q
  | .begin_ => VectorDrain.Begins g q
  | .pop b => PLift ((VectorInto.Query.pop b).Certificate q)
  | .count => PLift (VectorInto.Query.length.Certificate q)
  | .view => PLift (VectorInto.View q)
  | .finish => PLift (VectorDrain.Finishes q)
  | .close => VectorDrain.Closes g q
  | .discard => VectorDrain.Discards g q

def meaning? (g : Checked) (q : CheckedProc) (k : Kind) : Option (Meaning g q k) :=
  match k with
  | .reverse => body? q Rearrange.Reverse.code 3
  | .rotate => Rearrange.Rotate.Certificate.read? g q
  | .begin_ => VectorDrain.Begins.read? g q
  | .pop b => body? q (VectorInto.Query.pop b).code 1
  | .count => body? q VectorInto.Query.length.code 1
  | .view => body? q VectorInto.viewCode 1
  | .finish => body? q VectorDrain.finishCode 2
  | .close => VectorDrain.Closes.read? g q
  | .discard => VectorDrain.Discards.read? g q

structure Source (g : Checked) (name : String) where
  proc : CheckedProc
  found : g.findProc? name = some proc
  kind : Kind
  types : Types
  frame : Frame g proc types kind
  body : Meaning g proc kind

def source (g : Checked) (name : String) : Option (Source g name) := do
  match h : g.findProc? name with
  | none => none
  | some proc =>
    let k ← Kind.named? proc.decl.sourceName
    let t ← Types.read g proc k
    if ok : Frame g proc t k then return ⟨proc,h,k,t,ok,← meaning? g proc k⟩
    none

def targets (g : Checked) : List String :=
  g.procs.filterMap (fun q => (Kind.named? q.decl.sourceName).map (fun _ => q.decl.name))

end Vive.Compiler.Rendered.Compaction.Drain
