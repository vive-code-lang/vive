-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Traversal.Bytes.Rendered

/-! # Scoped byte visitor effects

    `access` checks the ordinary provider's length, load, store and
    write-then-refuse operations against the selected instructions.
    `visitor` checks a supplied Surface visitor and its linked workers.
    `Visitor.Certificate.exec` identifies its complete Reference return
    for all declared scalar inputs and arbitrary initial byte views.

    The serial visitor adds the logical key and one to the first byte.
    The visitor for the host traversal adds the low four bits of the key
    and one. Both return error 11 for an empty view and 7 for a width
    refusal. With a representable result, the serial visitor can report
    error 19 *after* its write. `Request.edited` identifies the resulting
    byte and the untouched memory around it for a backed view.
    `Access.write_cell` relates this edit to the parent offset in a
    scoped loan.

    `walk` composes those operations across the serial loop. The
    specification searches the *original* parent bytes for the first
    interrupting index. `Walk.Certificate.exec` proves the actual
    result, including a trap, and the exact final memory for a backed
    parent with length in the declared Count domain and in-domain
    scalar arguments. `Request.bounds` bounds the written prefix by
    the request and the available bytes. The stop and post-visit cast
    failure include their own byte in that prefix. An invalid index or
    byte value leaves the prefix ending just before that position.
    `run` applies this result at the captured public entry. With
    `flow = 1`, a typed error leads to an edit of the original parent's
    first byte, then a read of its complete length. The return carries
    `length * 100 + code`. `Walk.Public.Certificate.exec` identifies
    the full final memory and all result lanes, including vacancy on a
    scalar trap.

    [Rendered.certify](Bytes/Rendered.lean) follows a captured client
    and provider through the actual public C export. Given the same
    request and admissible caller storage, its theorem identifies the
    result variant and every final caller byte in both public return
    modes. A scalar trap preserves the written prefix and both old
    result words. [Source checks](../../checks/TraversalBytes.lean) -/
namespace ViveProofs.Traversal.Bytes
open Vive.Core Vive.Compiler.Correspondence Reference.Library.Bytes
variable (t : Supplied.Translation s root)

/-- The certificate refers to exactly the instance selected from the
    captured Surface client and its supplied Core provider. -/
structure Worker (name : String) (P : Checked → CheckedProc → Type) where
  symbol : String
  selected : Selection.symbolOf t.selected.named ⟨name,[]⟩ = some symbol
  actual : CheckedProc
  found : t.selected.graph.findProc? symbol = some actual
  plain : actual.decl.nativeLeaf = none
  proof : P t.selected.graph actual

private def certify {P : Checked → CheckedProc → Type} (name : String) (reader : ∀ p q, Option (P p q)) :
    Result (Worker t name P) := do
  match chosen : Selection.symbolOf t.selected.named ⟨name,[]⟩ with
  | none => throw s!"missing selected declaration {name}"
  | some symbol =>
    match found : t.selected.graph.findProc? symbol with
    | none => throw s!"missing selected worker {symbol}"
    | some q =>
      match plain : q.decl.nativeLeaf with
      | some _ => throw s!"{name} requires an ordinary worker"
      | none =>
        let some proof := reader t.selected.graph q | throw s!"unproved byte effects in {name}"
        return ⟨symbol,chosen,q,found,plain,proof⟩

def access (name : String) (op : Access.Operation) :=
  certify (P := fun p q => Access.Operation.Certificate p q op) t name op.certify?

def visitor (name : String) (kind : Visitor.Kind) :=
  certify (P := fun p q => Visitor.Certificate p q kind) t name (Visitor.certify? kind)

def walk (name : String) := certify t name Walk.certify?

def run := certify t root Walk.Public.certify?

end ViveProofs.Traversal.Bytes
