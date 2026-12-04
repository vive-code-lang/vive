-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectProfiles
import Vive.C.Objects.Bulk.Reader

namespace Vive.Compiler.Rendered.ObjectCopies
open Core C.Objects
open Native.ObjectC.Machine (Kind wide)

/-- A single worker with no invocation or local-pointer block. -/
def Atomic (w : Machine.Code) := ∀ l, Group.lookup w l = (w.fetch l).map .atom

private def atomic (w : Machine.Code) : Option (PLift (Atomic w)) := do
  let check (ts : C.Scalar.Tokens) (b : Option Machine.Block) :
      Option (PLift (Group.AtomicRow w (some ts) (some b))) :=
    match b with
    | none => none
    | some _ =>
      if h : Locals.Parser.parse w ts = none ∧ Group.negative w ts = false then
        some ⟨.parsed h.1 h.2⟩
      else none
  let rows ← Bulk.rows (fun _ => false) (Group.AtomicRow w) .absent check w.worker.blocks w.blocks
  return ⟨Group.lookup_atom (fun l => rows.down l rfl)⟩

abbrev Held (c : ObjectWorkers.Certificate p l root u) (pc i : Nat) (k : Kind) :=
  c.link.image.scope.kind i = k ∧ i < c.link.image.scope.vars.length ∧
    Typing.occupied (Reference.Typed.context c.link.target.notes c.link.image.proc pc).frame[i]!

abbrev Layout (c : ObjectWorkers.Certificate p l root u) (b : Bulk.Cycle c.link.image.worker g) :=
  b.temp < c.link.image.scope.vars.length ∧
  ∀ pc : Fin c.link.image.proc.code.size, C.label pc = g.header →
    Held c pc b.cursor (.number wide) ∧ Held c pc b.bound (.number wide) ∧
    Held c pc b.src (.view g.width) ∧ Held c pc b.dst (.view g.width)

def copies : ObjectProfiles.Relation := fun {_ l root} unit c =>
  Atomic c.link.image.worker ∧ ∃ hot, Machine.parse (unit true) (l.toModule.symbol root) = some hot ∧
    ∃ pair : Bulk.Pair hot c.link.image.worker, Layout c pair.cycle

private def read : ObjectProfiles.Reader copies := fun {_ l root} unit c => do
  match parsed : Machine.parse (unit true) (l.toModule.symbol root) with
  | none => throw "missing conditional copy worker"
  | some hot =>
    let pair ← Bulk.inspect hot c.link.image.worker fun i =>
      match c.link.image.scope.kind i with
      | .object t => some t
      | _ => none
    let some plain := atomic c.link.image.worker | throw "expected a fully parsed call-free copy worker"
    if ok : Layout c pair.cycle then
      return ⟨plain.down,hot,parsed,pair,ok⟩
    throw "the copy header requires live words and views"

abbrev inspect := ObjectProfiles.inspectWith read
abbrev readArtifact := ObjectProfiles.readWith read

end Vive.Compiler.Rendered.ObjectCopies
