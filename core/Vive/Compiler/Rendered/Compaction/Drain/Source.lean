-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.VectorDrain.Open
import Vive.Core.Reference.Library.VectorDrain.Close
import Vive.Core.Reference.Library.VectorDrain.View
import Vive.Core.Typing.Operands

/-! A range operation fixes its element type. A drain operation also
fixes the two nominal one-field wrappers around the compaction cursor. -/
namespace Vive.Compiler.Rendered.Compaction.Drain
open Core Reference.Library

inductive Kind where
  | reverse | rotate | begin_ | pop (back : Bool) | count | view | finish | close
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
  | _ => none

def Kind.range : Kind → Bool | .reverse | .rotate => true | _ => false

structure Wrappers where
  inner : Ty
  outer : Ty
  deriving DecidableEq

structure Types where
  element : Ty
  record : Option Wrappers
  deriving DecidableEq

def parameters (e : Ty) (w : Wrappers) : Kind → List (Ty × Bool)
  | .reverse => [(.buf e,true),(.word,true),(.word,true)]
  | .rotate => [(.buf e,true),(.word,true),(.word,true),(.word,true)]
  | .begin_ => [(.buf e,true),(.word,true),(.word,true),(w.outer,false)]
  | .pop _ => [(w.outer,true),(e,false)]
  | .count => [(.ref w.outer,true),(.word,false)]
  | .view => [(.ref w.outer,true),(.slice e,false)]
  | .finish | .close => [(w.outer,true),(.buf e,false)]

def variables (e : Ty) (w : Wrappers) : Kind → List Ty
  | .reverse => [.word,.word,.word]
  | .rotate => [.word]
  | .begin_ => [.compact e,w.inner,.word,.word,.word]
  | .pop _ => [w.inner]
  | .count => [.ref w.inner,.ref (.compact e)]
  | .view => [.ref w.inner]
  | .finish => [.word,w.inner]
  | .close => [e]

def fields (g : Checked) (q : CheckedProc) (e : Ty) (k : Kind) : Option Wrappers → Prop
  | none => k.range = true
  | some w =>
    let f := (Typing.env g q.decl default).fields
    k.range = false ∧ f w.outer = some [w.inner] ∧ f w.inner = some [.compact e]

instance : Decidable (fields g q e k w) := by unfold fields; split <;> infer_instance

def Frame (g : Checked) (q : CheckedProc) (t : Types) (k : Kind) :=
  let w := t.record.getD ⟨.word,.word⟩
  Kind.named? q.decl.sourceName = some k ∧ fields g q t.element k t.record ∧
    q.decl.args.map (fun v => (v.ty,v.live)) = parameters t.element w k ∧ q.decl.locals.map (·.ty) = variables t.element w k

instance : Decidable (Frame g q t k) := by unfold Frame; infer_instance

def Types.read (g : Checked) (q : CheckedProc) (k : Kind) : Option Types := do
  if k.range then
    let .buf e := (← q.decl.args.head?).ty | none
    return ⟨e,none⟩
  let f := (Typing.env g q.decl default).fields
  let slot := if k = .begin_ then 3 else 0
  let outer := (← q.decl.args[slot]?).ty.referent
  let [inner] ← f outer | none
  let [.compact e] ← f inner | none
  return ⟨e,some ⟨inner,outer⟩⟩

def Meaning (g : Checked) (q : CheckedProc) : Kind → Type
  | .reverse => PLift (Rearrange.Reverse.Certificate q)
  | .rotate => Rearrange.Rotate.Certificate g q
  | .begin_ => VectorDrain.Begins g q
  | .pop b => VectorDrain.Takes b g q
  | .count => PLift (VectorDrain.Measures q)
  | .view => VectorDrain.View g q
  | .finish => VectorDrain.Finishes g q
  | .close => VectorDrain.Closes g q

def meaning? (g : Checked) (q : CheckedProc) (k : Kind) : Option (Meaning g q k) :=
  match k with
  | .reverse => body? q Rearrange.Reverse.code 3
  | .rotate => Rearrange.Rotate.Certificate.read? g q
  | .begin_ => VectorDrain.Begins.read? g q
  | .pop b => VectorDrain.Takes.read? b g q
  | .count => body? q VectorDrain.lenCode 2
  | .view => VectorDrain.View.read? g q
  | .finish => VectorDrain.Finishes.read? g q
  | .close => VectorDrain.Closes.read? g q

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
