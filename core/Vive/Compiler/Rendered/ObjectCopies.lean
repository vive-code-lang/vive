-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectProfiles
import Vive.C.Objects.Bulk.Reader

namespace Vive.Compiler.Rendered.ObjectCopies
open Core C.Objects
open Native.ObjectC.Machine (Kind wide)

abbrev Held (c : ObjectWorkers.Certificate p l root u) (pc i : Nat) (k : Kind) :=
  c.link.image.scope.kind i = k ∧ i < c.link.image.scope.vars.length ∧
    Typing.occupied (Reference.Typed.context c.link.target.notes c.link.image.proc pc).frame[i]!

abbrev HeldBound (c : ObjectWorkers.Certificate p l root u) (pc : Nat) : Arg → Prop
  | .reg i => Held c pc i (.number wide)
  | .lit _ => True
instance : Decidable (HeldBound c pc b) := by cases b <;> unfold HeldBound <;> infer_instance

def input : Bulk.Loop w g → Kind
  | .fill p => (Native.ObjectC.stage p.shape).elim (.object p.shape) .number
  | .copy _ | .fixed _ => .view g.width
  | .slice p => .external p.src p.shape

abbrev Layout (c : ObjectWorkers.Certificate p l root u) (loop : Bulk.Loop c.link.image.worker g) :=
  let b := loop.counter
  (∀ i ∈ b.temp :: loop.refs, i < c.link.image.scope.vars.length) ∧
  ∀ pc : Fin c.link.image.proc.code.size, C.label pc = g.header →
    Held c pc b.cursor (.number wide) ∧ HeldBound c pc b.bound ∧
    Held c pc b.src (input loop) ∧ Held c pc b.dst (.view g.width)

def copies : ObjectProfiles.Relation := fun {_ l root} unit c =>
  ∃ hot, Machine.parse (unit true) (l.toModule.symbol root) = some hot ∧
    ∃ pair : Bulk.Transfer hot c.link.image.worker, Layout c pair.cycle

def read : ObjectProfiles.Reader copies := fun {_ l root _} t => do
  let c := t.baseline
  match parsed : t.hot.resolve (l.toModule.symbol root) with
  | none => throw "missing conditional range worker"
  | some hot =>
    let pair ← Bulk.inspect hot c.link.image.worker fun i =>
      match c.link.image.scope.kind i with
      | .object t | .external _ t => some t
      | _ => none
    if ok : Layout c pair.cycle then
      return ⟨hot,by rw [←t.hot.exact]; exact parsed,pair,ok⟩
    throw "the range header requires live operands of the parsed types"

abbrev inspect := ObjectProfiles.inspectWith read
abbrev readArtifact := ObjectProfiles.readWith read

end Vive.Compiler.Rendered.ObjectCopies
