-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Contents
import Vive.Compiler.Correspondence.Iteration.Programs
import Vive.Compiler.Correspondence.Iteration.Cells.Order
import ViveProofs.Surface.Frontend
import Vive.Source.Module

/-! # Serial range traversal

    Serial ranges compare their counter with the captured upper word.
    An inclusive loop exits before incrementing the last index. Collect
    recorded sites across the workers selected from one source snapshot.
    The declaration-level count includes each recorded site once, even in
    a recursive worker or nested loop. Execution may visit it repeatedly.
    A range entered at `first` and exhausted at `limit` has `limit - first`
    visits, with natural subtraction saturating at zero. For `..=`, the
    mathematical `limit` is the upper word plus one. A framed loop
    takes a separate step to bind the item after each successful test.
    Inspect `positions .guard` for the entered positions, `positions .binder`
    for deliveries and `Mark.received` for their operands and values.
    A loop over a single whole `table.rows[key]` selects the payload between the
    two offsets at `key` and `key + 1`. Apply `Valid.rowPrefix` or
    `Valid.rowExact` to the marks returned with its range certificate.
    `Valid.authoredRow` identifies this slice with the decoded line at
    the same key in the lexical table declaration. `Chain.rejected`
    identifies absence of an endpoint. Paired and explicitly bounded
    row traversals have a shared relative cursor. Their range certificate
    covers the sequence of indices and ordered commands.

    At a call with a one-byte window, `Frame.Order.Performs.cell`
    identifies its child descriptor and the worker history. For an
    ordinary worker `Performs.parent` follows the saved parent back to
    the caller. `Reference.Machine.leave_window` also identifies the
    memory resumed after either worker return.

    Use `Iteration.certifyCalls` with the selected worker name to
    observe a range at the moment its callback returns. The reader
    checks that each continuing lap passes through one such invocation.
    `CallRange.returned` relates the receipt indices to the actual
    returned-call events in order. `Valid.callPrefix` and
    `Valid.callExact` select an activation from that history.

    `Cells.certify` connects those visits to a writable byte view and
    the caller’s original `first` and `count` arguments. The designated
    callee receives its key and a one-byte loan at that position. When
    the parent length fits in a word, `Cells.Certificate.returned`
    identifies each activation’s consecutive keys starting at `first`,
    bounded by `count` and the available bytes. Exhaustion accounts for
    all `count` calls. The [client replay](../checks/TraversalCalls.lean)
    checks the byte walker and rejects changed calls and bounds. -/

namespace ViveProofs.Traversal
open Vive.Core Reference Vive.Compiler.Correspondence
open Iteration

abbrev Certificate (files : Vive.Source.Files) (root : String) :=
  (source : Surface.Translation files root) × SummaryTable source.selected.whole

def certify (files : Vive.Source.Files) (root : String) : Result (Certificate files root) := do
  let source ← Surface.certify files root
  return ⟨source, ← inventory source.selected.whole⟩

/-- The summary covers the actual selected definition of every named
    worker, including those reached through an imported source. -/
theorem worker (t : Surface.Selected input src catalog root) (table : SummaryTable t.whole)
    (found : t.graph.findProc? name = some q) :
    ∃ m ∈ t.whole.members, m.actual = q ∧ ∃ n ∈ table.val, Covered t.selection.context t.graph q m.authored n := by
  obtain ⟨m,part,_,rfl,_⟩ := t.worker found
  exact ⟨m,part,rfl,table.property.member part⟩

/-- The prefix law applies between an initializer and the next boundary
    of its activation. A false guard proves exhaustion. A break, return,
    refusal or a prefix cut short may leave an unvisited suffix. -/
structure Enumerates (marks : List Mark) : Prop where
  ordered : ∀ moment pre lo hi xs post, marks = pre ++ .begin lo hi :: xs ++ post → xs.all Mark.lap →
    positions moment xs = List.range' lo (positions moment xs).length ∧ (positions moment xs).length ≤ hi-lo
  exhausted : ∀ moment pre lo hi xs post, marks = pre ++ .begin lo hi :: xs ++ .exhausted :: post → xs.all Mark.lap →
    positions moment xs = List.range' lo (hi-lo)

  delivered : ∀ i src w, .received i src w ∈ marks → Input.at src i = some w

theorem enumerates (path : Chain initial marks final) : Enumerates marks := by
  constructor
  · rintro moment pre lo hi xs post rfl part
    exact path.ordered part moment
  · rintro moment pre lo hi xs post rfl part
    exact path.exactly part moment
  · intro i src w h
    exact path.received h

/-- For each loop in the worker, the *same* primitive effects, prepared
    calls and exit outcomes seen by Reference have the ordered index law.
    A provider can refuse after any prefix. -/
theorem returned (covered : Covered ctx graph q authored n) (sites : 0 < n)
    (arity : args.size = q.decl.args.length)
    (run : Provider.Execution graph policy oracle (Machine.frame q args) [] mem host
      (.returned ok slots) final state) :
    ∃ p : Frame.Order.Program, p.graph = graph ∧ p.context = ctx ∧ p.script.counts.length = n ∧
      ∃ pc i events, Frame.Order.Actual graph q policy (entrySlots q args) pc slots events ∧
        p.script.forms[i]? = some (.halt ok) ∧
        ∀ loop ∈ p.script.counts, ∃ r marks, resolve p.script loop = .ok r ∧
          Valid r p (entrySlots q args).size ∧ Records r p q.decl policy (entrySlots q args) i slots events marks ∧ Enumerates marks := by
  obtain ⟨p,rfl,same,order,size,proofs⟩ := covered.schedule sites
  obtain ⟨pc,i,events,physical,source,exit_⟩ := order.returned arity run
  refine ⟨p,rfl,same,size,pc,i,events,physical,exit_,?_⟩
  intro loop member
  obtain ⟨r,issued,proof⟩ := proofs loop member
  obtain ⟨marks,trace⟩ := (records_iff (r := r)).mpr source
  have width : (entrySlots q args).size = q.decl.slots.length := entrySlots_width arity
  rw [←width] at proof
  obtain ⟨_,walk⟩ := proof.follows trace
  exact ⟨r,marks,issued,proof,trace,enumerates walk⟩

end ViveProofs.Traversal
