-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Operation.Execution
import ViveProofs.Ownership.Divergence

/-!
# Private operation continuations, S-OWNER-008 through S-OWNER-011

`Vive.Compiler.Correspondence.Operation.client_source` relates a
successfully elaborated unit to its original operation syntax and
provider resolver. The prescription starts from that syntax. It
supplies the initial literals, additional anchored inputs, explicit
or inferred call arguments, selected branches and named results.
`Dispatch.exactRoot` and `Represents.anchor` check the root identity
in both the lexical and physical frames. `Dispatch.returned` gives
the current value and occupancy of a role on each reply.
`Dispatch.ambient` identifies the roles preserved across a handler.

The certificate checks the prescription against the selected worker.
On an ordinary serial return, the calls, indexed exchanges and buffer
drops occur with their actual arguments in the specified order. Each
reply selects the next lexical action. The ordinary outcome and the
values at all public positions follow the completed path. With literal
forwarding, `Operation.forwarded` identifies exactly one call and its
identical outcome. `Operation.publish_complete` identifies every live
role of a named return, including its implicit root.

For a client with a live root, `Operation.Certificate.identity`
traces the original physical value through every provider request,
each reply, and both public exits. The additional `retains` check
validates each provider implementation's retention of its named
formal throughout recursive forwarding. At each reached native call
the retained formal is absent from the operands. The
`operationRoles` report lists this theorem and `originalRoot` when
this check succeeds.

The `equivalence` direction of `operationRoles` also reconstructs
a physical execution from the private operation. The lexical
`Execution.program` interprets every selected private operation
recursively. Other workers supply their actual transitions. Each
indexed exchange uses `Marked.Exchange.replace` on its original
pair of values. Each disposal applies the release to the current
memory. `Execution.original` identifies the checked protocol in
this model. `Execution.Certificate.emits_iff` equates a finite role
execution with a serial Reference return, including its outcome,
the entire declared role vector, final memory and provider state.
`Execution.Certificate.tree_iff` gives the same equivalence at each
ordered tree of public responses and nested private invocations.
`Execution.Certificate.request_iff` gives the caller history, exact
arguments and state of a prepared request awaiting its reply.
`Execution.Certificate.retains` gives the original root in the
lexical result whenever the retention check succeeds. Inputs have
the declared shapes and occupancy and native suppliers meet the
typed payload contract. `Certificate.equivalence` runs this checker
on the previously selected operation.

`Execution.Certificate.interruptions` identifies the blocked
request and its current states. At a supplied Core fault it
identifies the actual faulting worker and the stack of pending
lexical calls. The physical unwind releases each caller’s
remaining values in stack order and preserves the diagnostic
and provider state.

`ViveProofs.Ownership.Divergence.operation_iff` equates an
infinite role execution with an infinite serial Reference
instruction stream, including divergence in a called local
worker whose caller remains suspended.

The inputs are the retained parsed declaration, physical role frame
and provider signatures. The checks compare each signature with the
selected graph's types, direct root dependencies, and occupancy on
entry, success and refusal. An invocation supplies the declared arity.
An interpretation of the occupancy masks as live values uses the
supplier's input and reply contract. The separate `ownerLifecycle`
profile covers the value-language body of a view-tied terminal in
S-OWNER-007. See `checks/Operations.lean` for both forms.
-/
namespace ViveProofs.Ownership.Operations
open Vive.Core Reference Vive.Compiler.Correspondence

structure Certificate (input : Checked) (catalog : Catalog) (root : String) where
  graph : Checked
  named : Selection.Names
  prepared : input.prepareRoots root = .ok (graph,named)
  worker : CheckedProc
  selected : graph.findProc? root = some worker
  stored : Operation.Stored catalog named graph worker

def certify (input : Checked) (catalog : Catalog) (root : String) : Result (Certificate input catalog root) := do
  match prepared : input.prepareRoots root with
  | .error why => throw why
  | .ok (graph,named) =>
    match selected : graph.findProc? root with
    | none => throw s!"missing selected worker '{root}'"
    | some worker =>
      let some stored ← Operation.stored catalog named graph worker | throw "requires a private operation declaration"
      return ⟨graph,named,prepared,worker,selected,stored⟩

theorem Certificate.execution (cert : Certificate input catalog root) (arity : args.size = cert.worker.decl.args.length)
    (seen : Provider.Execution cert.graph policy oracle (Machine.frame cert.worker args) [] m h (.returned ok out) n k) :
    ∃ calls, Marked.History cert.graph policy oracle cert.worker 0 (entrySlots cert.worker args) m h calls ok out n k ∧
      Operation.Follows ⟨entrySlots cert.worker args,calls⟩ cert.stored.meaning.plan calls (.returned ok out) ∧
        ∀ e ∈ calls, e.indexed :=
  cert.stored.meaning.execution arity seen

def Certificate.equivalence (cert : Certificate input catalog root) :
    Result (Operation.Execution.Certificate catalog cert.named cert.graph cert.worker) :=
  Operation.Execution.upgrade cert.stored cert.selected

def Certificate.rootPosition (cert : Certificate input catalog root) :=
  Operation.rootPosition cert.stored.origin.frame

theorem Certificate.originalRoot (cert : Certificate input catalog root) (kept : cert.stored.meaning.retains)
    (arity : args.size = cert.worker.decl.args.length) (live : args[cert.rootPosition]! = some v)
    (seen : Provider.Execution cert.graph policy oracle (Machine.frame cert.worker args) [] m h (.returned b out) n k) :
    out[cert.rootPosition]! = some v :=
  cert.stored.meaning.originalRoot kept arity live seen

end ViveProofs.Ownership.Operations
