-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Fields
import Vive.Compiler.Correspondence.Framed.Certificate
import Vive.Compiler.Correspondence.ResidentEdit.Report
import Vive.Compiler.Correspondence.SlicePair.Report
import Vive.Compiler.Correspondence.Whole
import Vive.Compiler.Correspondence.Iteration.Report
import Vive.Compiler.Correspondence.Tables.Report
import Vive.Compiler.Correspondence.Move
import Vive.Compiler.Correspondence.Progress
import Vive.Compiler.Correspondence.Scheduling
import Vive.Compiler.Correspondence.Tasks.Report
import Vive.Compiler.Correspondence.Unpack
import Vive.Compiler.Correspondence.Marked.Report
import Vive.Compiler.Correspondence.Operation.Report
import Vive.Compiler.ProofReport
import Vive.Surface.Annotation
import Vive.Compiler.Correspondence.Lexical.Borrowed.Report
import Vive.Compiler.Correspondence.Lexical.Services.Report
import Vive.Compiler.Correspondence.Lexical.Owned.Report

/-! Optional translation validation for the actual inputs of a coverage query.
    Keep the entry's source claims separate from the whole graph's link claim. -/
namespace Vive.Compiler.Correspondence
open Core
open JsonOutput (Value object encode)

private def proved (names claims assumptions : List String) :=
  ProofReport.proved (names.map ("Vive.Compiler.Correspondence." ++ ·)) claims assumptions

private def unsupported (d : Proc) (reason : String) :=
  ProofReport.unsupportedAt d.name (some d) none reason

private def expressions (cert : Expression.Certificate c q) : Value :=
  let pure := cert.body.actions.all Action.pure && q.decl.args.all (·.ty == .word)
  let arithmetic := ["Expression.Certificate.run","Arithmetic.stages_sound","Arithmetic.frameProduct_sound",
    "Arithmetic.divide_sound","Arithmetic.shifts","Arithmetic.shift_guard"]
  let claims := ["The entry evaluates word expressions and call arguments in source order, including byte reads and writes",
    "Checked addition, subtraction and multiplication refuse on overflow. Wrapping forms use arithmetic modulo 2^64",
    "Ordinary shifts check their counts and left-shift overflow. Wrapping counts are reduced modulo 64",
    "Division by zero refuses. The first refusal stops evaluation. Success returns the specified word and both ordinary exits preserve the specified memory"]
  if pure then
    proved (arithmetic ++ ["Expression.Certificate.progress"])
      (claims ++ ["For every input the entry terminates with sufficient fuel and leaves memory unchanged"])
      ["Resolved word expressions, live word inputs and a vacant final argument"]
  else
    proved arithmetic claims ["Resolved source expressions, declared inputs and a vacant final argument",
      "Ordinary Reference return, with each selected callee interpreted by its checked instructions"]

private def control (transitive : Bool) :=
  proved [if transitive then "Whole.Certificate.run" else "Frame.Certificate.run","Frame.Order.Valid.prefix","Frame.Order.Valid.returned",
      "Frame.Expansion.operands","Frame.Predicate.Valid.branch","Frame.Expansion.word",
      "Frame.Schedule.action","Frame.Schedule.call","Arithmetic.stages_sound","Arithmetic.frameProduct_sound",
      "Arithmetic.divide_sound","Arithmetic.shifts","Arithmetic.shift_guard"]
    ["Each finite history follows the typed source commands in order, including primitive effects, call outcomes and both ordinary exits",
     "Recorded scalar values survive later operand edits. Word tests follow their lexical short-circuit successors or publish the selected literal",
     "Word operators use the specified operands, arithmetic mode and refusal continuation, including on loop backedges",
     "Every completed framed execution has a corresponding execution in both directions with the same returned slots or fault, memory and provider state"]
    ["Lexical expansion, primitive operand typing, selected callees and frame arity",
     "The same external provider relation on both executions. A provider may record its trace in its state",
     "Local field transfers, loan cleanup and jumps may intervene. Fuel and fault locations can differ"]

private def values (transitive : Bool) :=
  proved [if transitive then "Whole.Certificate.run" else "Values.Certificate.run",
      "Frame.Order.Valid.prefix","Frame.Order.Valid.returned","Frame.Schedule.action","Frame.Schedule.call",
      "Frame.Expansion.operands","Frame.Predicate.Valid.branch","Frame.Expansion.word","Frame.Homes.same_call"]
    ["Each finite history follows the typed value commands, including local updates, calls and refusal exits",
     "Recorded comparisons select the lexical branch or Boolean result. Recorded operands survive intervening updates",
     "Each recorded word operation and its guards agree with their arithmetic rule",
     "Each completed execution corresponds in both directions, with the same returned slots or fault, memory and provider state"]
    ["Resolved brace syntax, checked annotations and ABI layouts. Lexical expansion includes signed bias, constant folding and omission of redundant guards",
     "The same provider relation on both executions. Fuel and fault locations may differ"]

private def ownership (graph : Checked) (root : String) (checks : ProofReport.EntryChecks graph root)
    (framed : Bool) : Value :=
  let claims := ["Both ordinary exits meet the authored frame occupancy"] ++ if framed then
    ["Retained unscoped references preserve their value. Typed loans inside an anchored result refer to the declared input"]
    else []
  let theorem_ := "Vive.Compiler.Correspondence." ++
    if framed then "Frame.Contract.returned" else "Expression.Certificate.returned"
  let assumptions := ["Resolved source types and parameter modes", "Declared inputs with valid aggregate loan roots and recursive storage layouts",
    "An ordinary return"]
  match checks.frame, checks.hosted with
  | .ok _, _ => ProofReport.proved
      [theorem_,"Vive.Core.Reference.FrameOccupancy.Composition.returned"] claims assumptions
  | _, some (.ok _) => ProofReport.conditional
      [theorem_,"Vive.Core.Reference.Provider.responds","Vive.Core.Reference.FrameOccupancy.Composition.Outputs.returned"]
      claims (assumptions ++ ["Each reached provider meets its output contract. See hostedFrame and providerABI"])
  | _, some (.error e) | .error e, none =>
    if let some (.ok a) := checks.arena then a.report
      [theorem_,"Vive.Core.Reference.Ownership.Arena.Certificate.parallel"] claims assumptions
    else ProofReport.unsupported graph e.procedure e.pc e.reason

/-- Transport the whole translation certificate through the available
    concrete execution semantics. A provider's behavior remains a premise. -/
private def sourceSafety (checks : ProofReport.EntryChecks graph root) : Option Value :=
  let direct := ["Vive.Compiler.Correspondence.Whole.Certificate.safe"]
  let assumptions := ["The sourceProgram assumptions and initially typed, funded resources"]
  let claims := ["Ordinary source returns meet the checked exit. Both returns and faults conserve resources"]
  let proof := match checks.tree with
    | some (.ok (.unwind _)) => "Vive.Compiler.Correspondence.Whole.Certificate.unwinds"
    | _ => "Vive.Compiler.Correspondence.Whole.Certificate.scheduled"
  let ordered := [proof,
    "Vive.Compiler.Correspondence.Frame.Ordered.returned","Vive.Compiler.Correspondence.Frame.Contract.returned"]
  let schedule := ["Every successful scheduler prefix preserves source action order in each activation and ownership across the task tree",
    "Release records persist. With byteAuthority, original storage stays backed and writes stay within mutable inputs",
    "A returning entry reaches its authored exit with the declared ownership and exact-root references"]
  if checks.frame.isOk then
    if checks.tree.any (·.isOk) then some (ProofReport.proved (direct ++ ordered) (claims ++ schedule) assumptions)
    else some (ProofReport.proved direct claims assumptions)
  else if checks.tree.any (·.isOk) then
    some (ProofReport.conditional ordered schedule (assumptions ++ ["The hostedExecution provider contracts"]))
  else if let some (.ok a) := checks.arena then
    some (a.report ["Vive.Compiler.Correspondence.Whole.Certificate.arena",
      "Vive.Compiler.Correspondence.Frame.Ordered.returned"] schedule assumptions)
  else if checks.hosted.any (·.isOk) then some (ProofReport.conditional direct claims
    (assumptions ++ ["Each provider gives the expected output shapes and balances incoming and outgoing assets"]))
  else none

/-- The scalar statement model starts with the resolved source syntax.
    Its unbounded loop relation is independent of the generated commands. -/
private def lexical (catalog : Catalog) (input graph : Checked) (named : Selection.Names) (q : CheckedProc)
    (proof : Result (Lexical.ProgramCertificate catalog graph named q.decl.name .vector))
    (types : ProofReport.TypeProof graph q.decl.name) : Value :=
  let equivalent := fun theorems claims assumptions =>
    ProofReport.withField (proved theorems claims assumptions) "direction" (encode "equivalence")
  match proof with
  | .error _ =>
    match Lexical.Borrowed.certifyClient catalog input graph named q.decl.name with
    | .error why => match Lexical.HostFrame.report catalog input graph named q <|>
        Lexical.Borrowed.nominalReport catalog input graph named q <|>
        Lexical.Borrowed.libraryReport catalog input graph named q with
      | some proved => proved
      | none => Lexical.Owned.fallback catalog graph named q types why
    | .ok _ => equivalent ["Lexical.Borrowed.Certificate.emits_iff","Lexical.Borrowed.Certificate.backward",
        "Lexical.Borrowed.Certificate.locality","Lexical.Borrowed.Certificate.exchange"]
      ["Each finite lexical result or refusal agrees with the selected worker, including the complete final memory",
       "Lengths, span elements and packed byte reads use the named input view. Stores check the index and byte value",
       "Calls pass their evaluated words and named views in declaration order. Each loan returns its original descriptor",
       "Supplied value protocols bind raw inputs by name and publish the selected alternative with its checked payload",
       "A later refusal preserves preceding writes. Joined tasks follow the serial Reference admission policy",
       "The outcome depends only on readable views. Writes are confined to editable views. Invocations with independent read and write footprints can exchange order"]
      ["Retained declarations with resolved names and nominal type annotations, and the named statements of supplied implementations",
       "Initial word and view arguments with the declared storage media, vacant outputs and supplied Reference memory"]
  | .ok _ => equivalent ["Lexical.ProgramCertificate.emits_iff","Lexical.ProgramCertificate.observe"]
    ["Each finite lexical result or refusal is possible exactly when the selected Reference worker returns it",
     "Records concatenate fields in declaration order. Tagged values carry the active payload and zero padding",
     "Postfix propagation forwards the exact error immediately, padding it for the enclosing Result",
     "Statement matches, pattern bindings and record unpacking evaluate the subject once and snapshot the chosen fields",
     "Domain checks, mutable bindings, lexical scopes, branches and loops follow the resolved statements",
     "Counted loops capture the endpoint once and visit consecutive indices below it until exhaustion or an early exit",
     "Nested calls evaluate operands in source order and use the resolved definitions, including recursive calls",
     "Each completed Reference run preserves memory and provider state. Refusal leaves every result slot vacant"]
    ["Retained copyable declarations with their resolved names and nominal type annotations",
     "Ordered input words and vacant result slots at entry. Values outside the declared shapes refuse"]

private def sourceClaims (transitive : Bool) (catalog : Catalog) (input graph : Checked)
    (named : Selection.Names) (q : CheckedProc) (checks : ProofReport.EntryChecks graph q.decl.name)
    (packet := Lexical.packetCheck catalog graph named q.decl.name) : List (String × Value) := Id.run do
  let source := catalog.retained q.decl.name
  let safe := if transitive && source.isOk then sourceSafety checks else none
  let pair := fun e o => [("sourceEvaluation",e),("sourceOwnership",o)] ++ safe.toList.map ("sourceSafety", ·)
  let fail := unsupported q.decl
  let bad := fun e => pair (fail e) (fail e)
  match source with
  | .error e => return bad e
  | .ok (.value c) =>
    let typed := match Surface.Annotation.certify c.types c.templates c.fn with
      | .error e => unsupported {q.decl with location := s!"{c.fn.path}:{e.site.line}:{e.site.column}"} e.reason
      | .ok _ => ProofReport.proved
        ["Vive.Surface.Annotation.certify_iff","Vive.Surface.Annotation.Typed.recorded",
         "Vive.Surface.Annotation.Typed.procedure","Vive.Surface.Annotation.Typed.numericInstance",
         "Vive.Surface.Annotation.Instantiates.unique"]
        ["The independent checker accepts exactly the derivable annotations of this resolved body",
         "Signatures, local scopes, both arms and ordered call arguments agree with their recorded types and numeric instances"]
        ["Parsed and resolved expressions, nominal domains and template origins",
         "This claim concerns types. Ownership permissions, runtime values and evaluation are checked separately"]
    let c := c.concrete named
    let expanded := fun all => pair (values all) (ownership graph q.decl.name checks true)
    let rows := match Expression.certify c q with
      | .ok cert => pair (expressions cert) (ownership graph q.decl.name checks false)
      | .error _ =>
        if transitive then expanded true else match Values.certify c input graph named q with
          | .ok _ => expanded false
          | .error e => bad e
    return if c.adapter?.isSome then rows else ("sourceTyping",typed) :: ("sourceLexical",lexical catalog input graph named q packet.get checks.types) :: rows ++
      Marked.claims (Marked.selectProviders named c) q (some graph) ++ Tasks.claims c graph q
  | .ok (.framed s) =>
    if let .error e := Frame.contract s q then return ("sourceContract",fail e) :: bad e
    let sig := match checks.types with
      | .error e => ProofReport.unsupported graph e.procedure e.pc e.reason
      | .ok _ => proved ["Frame.Contract.checkedExit"]
          ["After frame expansion the slot types, entry modes, exit occupancy, loan origins and child windows agree with the checked signature",
           "Every reachable abstract return satisfies that signature and the local disposal obligations"]
          ["Resolved Surface signature and annotated Core control flow", "No concrete execution claim"]
    let rows := fun e o => ("sourceContract",sig) :: pair e o
    let owned := if (Frame.unpack? s q).isSome then
      proved ["Frame.Unpack.run"]
        ["Unpacking transfers the exact field, vacates its container and preserves their declared loan parent",
         "The procedure succeeds with the authored occupancy and unchanged memory"]
        ["Declared input arity and occupancy, the source product holds one value borrowed from its parent",
         "At least two Reference steps"]
      else ownership graph q.decl.name checks true
    if let .ok c := s.expression input then
      if let .ok cert := Expression.certify (c.concrete named) q then return rows (expressions cert) owned
    if transitive then return rows (control true) owned
    match Frame.certify s input graph named q with
    | .ok _ => return rows (control false) owned
    | .error e => return rows (fail e) owned

private def selected (packageInput : Bool) : Value :=
  proved (["Selection.Validation.entry","Selection.Validation.call",
        "Selection.materialize_omitted","Selection.Implements.visited","Alignment.Site.live","Frame.Order.Authored.live",
        "Selection.Validation.callback","Selection.Validation.key","Selection.Validation.derived",
        "Selection.Validation.view","Selection.Validation.wordCopy",
        "Selection.Validation.traversal","Selection.Validation.observedKey","Traversal.field_order","Traversal.Matches.execution",
        "Selection.Validation.reference","Selection.Validation.run"] ++
        if packageInput then ["Selection.Validation.package","Selection.Validation.opaqueBinding"]
        else ["Selection.Validation.definition"])
      ["Reached workers preserve method selection, type arguments, declared loan origins, literal bytes and callbacks",
       "Generic views use the instantiated element layout. Copies of live words preserve the assignment effect",
       "Derived key operations follow the ordered field recipes. External bindings retain their declarations",
       "The instantiated input and linked graphs admit the same finite outcomes, memory and provider state in both directions"]
      ["Checked input declarations, method rows, object layout and the structural key library",
       "The same provider oracle on both sides. Instruction counts and fault locations may differ"]

private def whole {v : Selection.Validation src linked graph named root}
    (cert : Whole.Certificate catalog v) : Value := Id.run do
  let mut framed := 0
  let mut operations := 0
  let mut values := 0
  let mut generated := 0
  let mut core := #[]
  let mut foreign := #[]
  for m in cert.members do
    match m.authored with
    | some (.framed s) =>
      if s.operation?.isSome then operations := operations + 1
      else if (Framed.retained m.authored).isSome then framed := framed + 1
      else generated := generated + 1
    | some (.value e) =>
      if e.adapter?.isSome then generated := generated + 1 else values := values + 1
    | none =>
      if m.actual.decl.nativeLeaf.isSome then foreign := foreign.push m.chosen.decl.sourceName
      else if (Selection.instanceOf named m.proc.decl.name).isNone then generated := generated + 1
      else core := core.push m.chosen.decl.sourceName
  let claims := proved ["Whole.Certificate.run","Whole.Certificate.member","Whole.Certificate.framed","Whole.Certificate.value",
      "Frame.Order.Valid.prefix","Frame.Schedule.action","Frame.Schedule.call","Frame.Expansion.word",
      "Frame.Order.History.callOutcome","Frame.Order.Reply.worker",
      "Frame.Expansion.operands","Frame.Predicate.Valid.branch","Frame.Homes.same_call"]
    ["All retained framed, operation and brace bodies, including recursive and generic instances, are interpreted together",
     "Each remaining worker has an admitted Core definition, a generated adapter or key recipe, or a declared provider",
     "Every recorded call identifies a refused window preflight or the prepared arguments and restored parents. Local replies have a callee history ending at the declared return",
     "The source and target programs have the same finite outcomes, memory and provider state in both directions"]
    ["Lexical expansion and operand typing in each defining scope, including brace operators, constants, guards, ABI layouts and expansion of exclusive slice bounds",
     "Declared input frames and selected Core originals",
     "Reference semantics with the same provider oracle. Fuel and fault locations may differ"]
  let .object fields := claims | return claims
  return object (fields ++ [("workers",object [
    ("framed",encode framed),("operations",encode operations),("values",encode values),("generated",encode generated),
    ("core",encode core),("providers",encode foreign)])])

private def schedule {v : Selection.Validation src linked graph named root}
    (d : Proc) (cert : Whole.Certificate catalog v) : List (String × Value) :=
  let assumptions := ["Source expansion and selection as in sourceProgram. Common inputs, grants, run options and policy",
    "Matching launch decisions and replies from corresponding native leaves, including waits",
    "Observations erase program counters and fault messages"]
  let replay := proved ["Scheduling.stock_equivalent","Scheduling.hosted_equivalent","Scheduling.recording_stock","Scheduling.recording_driven",
    "Scheduling.stock_diverges","Scheduling.hosted_diverges","Scheduling.stock_total","Scheduling.hosted_total",
    "Scheduling.execute_replay","Scheduling.callable_replay","Scheduling.callable_total"]
    ["Every finite Reference schedule in either graph has a schedule in the other with the same actions, worker paths and intermediate states",
     "A tick can be repeated or omitted for unconditional jumps. The ticks of all other actions agree, including waits, cancellation polls and joins",
     "The trace preserves memory, leases, grant and bank state, pending workers, provider state and the first failed visit",
     "One graph admits an infinite schedule of live visits exactly when the other does, including repeated provider waits",
     "For any postcondition on the terminal outcome, held grants, banks, world and host state, the two graphs agree on whether every schedule terminates successfully with that postcondition",
     "The selected built-in runner has the same public result as a replay of the source workers, including released-bank receipts",
     "When a callable entry uses the scheduler and passes admission, a total source contract ensures its result at every sufficient execution budget"]
    assumptions
  let (clock,actions) := match Scheduling.certify cert.meaning graph root with
    | .ok _ =>
      let exact_ := proved ["Scheduling.stock_clock","Scheduling.hosted_clock","Scheduling.schedule","Scheduling.hosted","Scheduling.execute"]
        ["At the same ticks, both graphs select the same worker actions, including forks, joins, provider waits and cancellation polls",
         "The frame data, saved callers, memory, grants, banks, protocols and host state agree after each visit",
         "At each fuel budget, the built-in Reference runner has the same result, including fuel exhaustion"] assumptions
      (exact_,replay)
    | .error e =>
      let act := match Scheduling.certify cert.meaning graph root .actions with
        | .error reason => unsupported d reason
        | .ok _ => replay
      (unsupported d e,act)
  [("sourceSchedule",clock),("sourceInterleaving",actions)]

private def framed {v : Selection.Validation src linked graph named root}
    (cert : Whole.Certificate catalog v) (entry : Proc) : List (String × Value) := Id.run do
  unless cert.members.any (fun m => (Framed.retained m.authored).isSome) do return []
  let status := match Framed.certify cert with
    | .ok _ =>
      proved ["Framed.retained_iff","Framed.Body.source","Framed.Certificate.replaces","Framed.Certificate.framed",
        "Framed.Certificate.observations_iff","Framed.Certificate.shared_effects","Frame.Order.execution_iff",
        "Frame.Order.Serial.current_iff","Frame.Order.Valid.effect_prefix","Frame.Order.Effects.invocation",
        "Frame.Order.Phases.Samples.observed","Frame.Order.ObservedAction.physical","Framed.Body.Properties.called",
        "Framed.Certificate.run","Framed.Certificate.traversals","Framed.rangeHead_written",
        "Framed.readProgram_resident","Framed.EditorSource.arity","Framed.path_coordinates",
        "Framed.Certificate.properties","Framed.Body.Properties.singleton","Framed.Body.Publications.scope","Framed.Body.Publications.execution",
        "Framed.failure_role","Framed.Body.Properties.settled","Framed.Body.Properties.delivered","Framed.CallOutputs.Delivered.worker","Frame.Order.Passage.crossed",
        "Framed.branch_recorded","Framed.Body.Properties.decides","Framed.Condition.Evaluation.written",
        "Framed.Collection.written_bytes","Framed.Collection.select_mask","Framed.Collection.bit_selected",
        "Framed.Collection.Bitmap.Valid.answer","Framed.Collection.written_keys","Framed.Collection.Pattern.Valid.answer","Framed.Collection.Reading.Valid.reaches",
        "Framed.inspectOperand_scope","Framed.Condition.Evaluation.interpreted","Framed.Condition.Leaf.Run.original",
        "Framed.Condition.Answers.join_iff","Framed.Condition.Leaf.Run.tested",
        "Framed.Callee.recorded","Framed.Body.Properties.invocation","Framed.InvocationPlan.Targets.selected",
        "Framed.Body.Properties.argument_prefix","Framed.InvocationPlan.Timeline.arrived",
        "Framed.InvocationPlan.Staged.order","Framed.InvocationPlan.Staged.visits",
        "Framed.InvocationPlan.Timeline.issued","Framed.InvocationPlan.Issued.fields","Framed.InvocationPlan.Issued.reference",
        "Framed.InvocationPlan.Issued.projected","Framed.Callee.evaluate_scope","Framed.PlaceScope.loan_iff",
        "Framed.PlaceScope.field_iff","Framed.Address.direct_iff","Framed.Body.Properties.separated","Framed.FieldLoan.Route.prefix",
        "Framed.Body.Properties.custody","Framed.Custody.Receipt.authored","Framed.Custody.Loan.Carries.holds",
        "Framed.Custody.Receipt.visible","Framed.Custody.Receipt.current",
        "Framed.FieldLoan.child_spec","Framed.FieldLoan.Follows.read","Framed.Arguments.observed",
        "Framed.Address.Valid.place","Framed.Address.Valid.loan","Framed.InvocationPlan.Exchanged.fields","Framed.FieldLoan.Opened.layout",
        "Framed.Address.Restored.worker","Framed.InvocationPlan.Valid.worker",
        "Framed.Body.Properties.serial_grants","Framed.Grants.Presented.acquired","Framed.Grants.IndexedValue.authored","Framed.Grants.IndexedValue.unique",
        "Framed.Grants.Bound.field","Framed.Grants.Presented.entry","Framed.Grants.Bound.restored","Framed.Grants.Bound.settled",
        "Framed.Body.Properties.grants_at","Framed.Grants.Route.Valid.issued","Framed.Grants.Route.Issued.image","Framed.Grants.Requested.read",
        "Framed.window_recorded","Framed.Windows.Rows.original","Framed.Windows.Rows.position",
        "Framed.Body.Properties.windows_at","Framed.Windows.Invocation.requests","Framed.Windows.Invocation.counts","Framed.Windows.Invocation.carrier",
        "Framed.Windows.Invocation.fits_iff","Framed.Windows.Invocation.declined_iff","Framed.Windows.Invocation.refuses",
        "Framed.Windows.Invocation.worker","Framed.Windows.Invocation.restored",
        "Framed.indexed_recorded","Framed.Body.Properties.assignment_at","Framed.Indexed.Prepared.syntax","Framed.Indexed.Prepared.prefix",
        "Framed.Indexed.Staged.order","Framed.Indexed.Staged.saved","Framed.Indexed.Staged.replacement",
        "Framed.Body.Properties.serial_store","Framed.Indexed.Views.Ready.authored","Framed.Indexed.Views.Run.span",
        "Framed.Indexed.Views.Outcome.accepted","Framed.Indexed.Views.Outcome.refusal","Framed.Indexed.Views.Outcome.preserves","Framed.Indexed.Views.Outcome.replaced",
        "Framed.cell_recorded","Framed.inner_snapshot","Framed.Indexed.typed","Framed.Body.Properties.serial_lookup",
        "Framed.Indexed.Cells.Response.read","Framed.Indexed.Cells.Response.refusal","Framed.Indexed.Cells.Reading.snapshot","Framed.Indexed.Cells.Loaded.array",
        "Framed.view_recorded","Framed.Body.Properties.serial_view","Framed.Indexed.Views.Located.prefix",
        "Framed.Indexed.Views.Lookup.authored","Framed.Indexed.Sample.actual.prefix","Framed.Indexed.Views.Lookup.accepted",
        "Framed.Indexed.Views.Lookup.published","Framed.Indexed.Views.Lookup.refusal",
        "Framed.path_recorded","Framed.Body.Properties.serial_resident","Framed.Indexed.Subscripts.Ordered.prefix",
        "Framed.Indexed.Residents.Located.at_index","Framed.Indexed.Residents.AtCell.accepted","Framed.Indexed.Residents.AtCell.refusal",
        "Framed.Indexed.Residents.Lookup.authored","Framed.Indexed.Residents.Lookup.value_iff","Framed.Indexed.Residents.Lookup.published",
        "Framed.field_recorded","Framed.Body.Properties.serial_enclosing","Framed.Indexed.Parents.Available.during",
        "Framed.Indexed.Parents.Earlier.prefix","Framed.Indexed.Parents.Posted.step","Framed.Indexed.Parents.Plan.interpreted",
        "Framed.Indexed.Parents.Lookup.snapshot","Framed.Indexed.Parents.field_syntax","Framed.Indexed.Parents.Published.member",
        "Framed.Body.Properties.serial_exchange","Framed.Indexed.Edits.Updated.accepted","Framed.Indexed.Edits.Updated.refusal",
        "Framed.Indexed.Edits.Updated.published","Framed.Indexed.Edits.replaced","Framed.Indexed.Edits.siblings",
        "Framed.Indexed.Edits.Workers.Editor.runs","Framed.Indexed.Edits.Workers.Input.Runs.unique",
        "Framed.Body.Properties.serial_nested","Framed.Indexed.Edits.Nested.Performed.authored","Framed.Indexed.Edits.Nested.Performed.named_result",
        "Framed.Indexed.Edits.Nested.Outcome.accepted","Framed.Indexed.Edits.Nested.Outcome.others","Framed.Indexed.Edits.Nested.Outcome.refused",
        "Framed.pair_recorded","Framed.Body.Properties.serial_pair","Framed.PairCall.Presents.split","Framed.PairCall.Presents.ranges",
        "SlicePair.Header.input","SlicePair.Selected.invocation","SlicePair.Request.grant_iff","SlicePair.Input.granted",
        "Framed.editor_recorded","Framed.Body.Properties.serial_editor","Framed.EditCall.Called.prepare","Framed.EditCall.Called.returns",
        "Framed.EditCall.Literals.hoisted_value","ResidentEdit.Header.input","ResidentEdit.Worker.atCall",
        "Framed.repeat_recorded","Framed.Body.Properties.serial_repeat","Framed.Repeat.Selected.reply",
        "Framed.Body.Properties.reassembled","Framed.Residence.Place.Motion.move","Framed.Residence.Track.Touches.source",
        "Framed.InvocationPlan.Timeline.supplied","Framed.InvocationPlan.Timeline.worker",
        "Frame.Expansion.ordered_operands","Frame.Expansion.at_call","Frame.ReadUse.Timeline.worker",
        "Frame.Expansion.word","Frame.Predicate.Valid.branch"]
        ["Every retained framed worker has an independent interpretation from its whole block of source tokens",
         "For every ordinary return, both whole programs have the same per-caller observations with identical memory and provider state between consecutive effects. Each completed call uses its actual prepared inputs in a worker execution or a reply from the given provider. The paired instruction and effect histories of active and suspended workers characterize exactly the serial machine prefixes",
         "From a recorded condition’s start, a returning caller evaluates the demanded operands of its written Boolean tree in order until the branch is decided or interrupted",
         "Each demanded word test answers its written unsigned relation. A plain left word or literal retains its value at its lexical read before the right operand runs",
         "A returning caller visiting a recorded word-list, literal byte-set or interval membership test with evaluated inputs passes the continuation selected by membership in the original set",
         "Each written for header in the active lexical body corresponds in order to a checked typed traversal",
         "In each evaluation of a recorded logical call, every supplied or forwarded operand’s entry and ready positions are visited exactly once in order before the call. At an intermediate instruction, the current prefix contains precisely the operand boundaries through that position",
         "For each recorded logical call, the selected worker receives unmarked word names and declared nominal word fields at their formal positions with their values from the ordered lexical reads",
         "A worker receives a shared reference to a value exactly when the written path selects that value at the loan’s lexical read, following declared fields through opened slots or record values in the same history as scalar arguments",
         "At a consuming logical call, every explicit loan has a concrete acquisition of the same value as its lexical read. Each existing component of its source slot stays accessible throughout the suffix from that acquisition, including moves between enclosing records and their separate field slots",
         "During each explicit shared loan, all explicit edit or move arguments of recorded logical calls use a different root or diverge at a field. This holds through the consuming call, for both lexical names and instantiated ordinals",
         "A reference formal that implicitly borrows an owner is checked against the exact place and field path. A byte literal argument keeps its uncut descriptor and its contents",
         "Each direct edit or move, including an opened field, passes its invocation-time contents to the declared formal. The same place then receives its last corresponding reply value or vacancy",
         "Each recorded sequence grant in a logical call has a descriptor in the selected parameter slot. The descriptor either occupies the named place directly or comes from a successful acquisition whose source is that place or its projected reference. For an indexed grant, the earlier visits identify each written subscript and member in order. Applying those selectors to the original receiver gives the unique value from which the descriptor was issued. A dense octet loan carries the original bytes, an element loan encodes the array or slice in a fresh region, and slice.open selects its requested range in the original backing. Explicit bounds have ordered visits with the same coordinate values in the present call. A prepared worker receives the descriptor or the exact chosen window at the declared parameter position. Window returns restore the parent descriptor. On every path after a consuming call that returns from the enclosing procedure, a byte or element loan has a matching retirement after the call. An editable array decodes the region into its original place, and a shared lender keeps its contents at retirement",
         "An invoked physical window inside a logical procedure uses its written parent and evaluated coordinates, in source order, including a reused snapshot before later edits. The current lexical evaluation visits each coordinate’s entry and ready position exactly once. Its parent descriptor either occupies the named slot or was issued from that slot’s dense octets",
         "A window call passes preflight exactly when all parent descriptors and stored coordinates exist and their mathematical ranges fit. Each window supplies its exact child view and the reply restores its parent. With all operands initialized, an out-of-bounds window follows the refusal edge with the preflight slots, memory, stack and provider state",
         "A published owner carries its field’s reply value through enclosing product transfers. An intervening source action that might alter it or a partition of the field itself has a concrete prefix still holding that value",
         "For either logical call exit with a result plan, a returning caller passes the point where each destination holds its last corresponding reply value and unbound fresh refusal results are vacant",
         "Each recorded assignment to indexed typed storage retains the parsed destination and replacement. Its current evaluation reaches each index’s entry and ready position once in order, then the replacement’s entry and ready position. The indices at that final position use their values from their individual reads",
         "In a serial prefix with frame and object certificates, typed inputs, backed views, packed initial store and conforming provider replies, a ready mutable typed view assignment executes its projections and store. It succeeds precisely for in-bounds selectors and a representable current row when projecting a member. Refusal preserves the memory after operand evaluation. Success preserves each sibling and a representable replacement reloads in the selected member of the current row",
         "A direct typed subscript or one whose inner index may edit its receiver records its enclosing expression and original subscript. Under the same serial frame and object conditions, each recorded cell lookup executes finite preparatory transfers and selects the resident, descriptor or representable typed-view value at its index, or refuses with the current slots and memory. For a nested snapshot, the lookup uses the enclosing value from an actual visit before evaluating the subscript, even when a call in that subscript edits its parent",
         "For a path of named fields and inline-array subscripts through a typed view whose inner indices preserve the receiver, each written subscript has its own concrete visit in order, with the intervening memory and provider effects. Under the same serial conditions, reaching the final read yields the result of selecting those fields and evaluated indices from the first complete decoded row. If the selection is absent, that read takes the refusal edge with the current slots and memory",
         "Under the same serial conditions, reaching any subscript of a resident path whose inner indices preserve the receiver identifies the earlier subscripts and field loans, in order from the original named receiver. The current loan succeeds exactly when that collection contains the indexed element. Otherwise the machine takes the refusal edge with its current slots and memory. At the final copy, the result is the unique value selected by the original fields and the indices at their respective visits",
         "Under the same serial conditions, a snapshot is the value of the exact enclosing source expression throughout evaluation of its subscript. A concrete earlier instruction published that value in the consuming slot before the subscript began. The remaining events connect the publication to its current use. This interpretation composes nested indices and named fields back to the original view or resident, accommodating calls that edit the original storage. A field copied from the selected cell has the value of its declared members in order",
         "Under the same serial conditions a direct resident assignment exchanges one array or buffer element using the index saved before its replacement was evaluated. When the cell exists, the receiver slot contains the revised collection and the replacement slot receives its old element. Every sibling is preserved. A missing cell takes the refusal edge with the post-evaluation slots and memory",
         "Each certified typed exchange implements the part of its written assignment starting at the selected row. Its public arguments contain the revised row, remaining indices and displaced value on success, and retain the original row, indices and replacement on refusal. Its result and final memory are unique for every provider",
         "A nested typed exchange uses its written fields and saved indices to select one path through arrays, buffers, sparse tables and cells. Under the same serial conditions it succeeds exactly when the path exists and each buffer cursor admits its index. For buffer lengths that fit in a word, presence alone suffices. Success writes the replacement, displaces the old leaf and preserves disjoint paths. Refusal preserves the storage and replacement as they stood after evaluation. Either exit restores each borrowed row to its original position and resumes the corresponding continuation",
         "At a written split.call or ranges.call under the same serial conditions, the actual caller supplies its named buffer or current child, relative cut or endpoints and state columns in order. Its execution is equivalent to preflight and the selected two-child handler’s reply. A failed grant leaves all public inputs and both states intact. Success supplies the backing and two windows in request order. For a representable backing length and valid parent these are exactly the disjoint requested intervals. The two ordinary edges publish the handler’s owner and state with the original coordinates. A fault passes through the wrapper with its original reason and states",
         "At a written edit.call under the same serial conditions, the selected adapter receives the named owner, child bounds when present, the relative index and each supplied or forwarded state operand in order, including hoisted literals. Its type arguments select the written handler through the linked method bindings. With representable buffer length, valid child bounds and an accurate sparse count, the caller's execution is equivalent to resident preflight and one handler invocation for a present cell. Either ordinary reply reinstalls the returned element and state before resuming the corresponding continuation. A missing cell refuses with the original public arguments and a handler fault unwinds the caller",
         "At a written buffer.repeat under the same serial conditions the selected call supplies the named destination, count and seed in order. Its single allocation request determines the returned memory and status. Success sets only the destination to a full buffer of that many copies. Refusal preserves the complete caller frame. The worker takes at most 391 Reference instructions",
         "Each nonempty logical return or fail with one operand per declared destination has ordered evaluation and publication prefixes carrying its final named results",
         "The interpretation preserves both exits, faults, final memory and provider state across linked calls"]
        ["Retained tokens after lexing, indentation, family and static expansion, with the original lexical declarations and imports",
         "Expression parsing, types, record layouts and named Core primitive resolution",
         "Other definitions retain the sourceProgram interpretation, including operation declarations, brace bodies, generated wrappers and Core providers",
         "Reference execution under the same run policy and provider oracle, with instruction counts and fault locations abstracted"]
    | .error e => unsupported entry e
  return [("sourceFramed",status)]

structure Reader where
  packageInput : Bool
  catalog : Catalog
  src : Selection.Inputs
  input : Checked

def Reader.claims (reader : Reader) (graph : Checked) (named : Selection.Names) (q : CheckedProc)
    (checks : ProofReport.EntryChecks graph q.decl.name)
    (packet := Lexical.packetCheck reader.catalog graph named q.decl.name) : List (String × Value) := Id.run do
  let ⟨packageInput,catalog,src,input⟩ := reader
  unless q.decl.params.isEmpty && !q.decl.isMethod && q.decl.nativeLeaf.isNone do
    let no := unsupported q.decl "requires a concrete local procedure"
    return [("sourceEvaluation",no),("sourceOwnership",no),("selectedLink",no),("sourceProgram",no)]
  let scheduled := graph.procs.any (fun body => Parallel.hasGate body || Capabilities.usesSchedule body)
  let report_ := fun link program all (extra : Option (List (String × Value))) =>
    [("selectedLink",link),("sourceProgram",program)] ++
      (if scheduled then extra.getD [("sourceSchedule",program),("sourceInterleaving",program)] else []) ++
      sourceClaims all catalog input graph named q checks packet ++ Marked.graphClaim catalog named graph q ++
      Operation.claims catalog named graph q ++
      Tables.report catalog.tables graph named q.decl.name
  match Selection.validate src input graph named q.decl.name with
  | .error e => return report_ (unsupported q.decl e) (unsupported q.decl e) false none
  | .ok validation =>
    match Whole.certify catalog validation with
    | .error e => return report_ (selected packageInput) (unsupported q.decl e) false none
    | .ok cert =>
      let extra := if scheduled then some (schedule q.decl cert) else none
      return framed cert q.decl ++ report_ (selected packageInput) (whole cert) true extra ++ Iteration.report cert ++ ResidentEdit.report cert ++ SlicePair.report cert

def report (files : Option Source.Files) (input : Checked) : Reader :=
  let catalog := match files with
    | some f => fileCatalog f input
    | none => Catalog.ofProgram input fun _ => .ok none
  ⟨false,catalog,Selection.standalone input,input⟩

def reportPackage (units : List Package.Unit) (sources : List Package.Admitted) (input : Checked) : Reader :=
  ⟨true,packageCatalog sources input units,Selection.packages units,input⟩

def reportLink (before after : Checked) (rename : Link.Renaming) (entry : String) : Result Value := do
  let q ← before.procedure entry
  match Move.certify before after rename entry with
  | .error e => return unsupported q.decl e
  | .ok _ =>
    return proved ["Move.Certificate.target","Move.Certificate.key","Move.Certificate.run","Move.Certificate.provider"]
      ["Rechecking the moved entry preserves selected typed targets, frame ownership, and Reference execution"]
      ["Proposed procedure renaming, unchanged nominal types and the same provider oracle", "Fault locations may differ"]

open ProofReport (field? verdict?)

private theorem status_whole {v : Selection.Validation src linked graph named root}
    (cert : Whole.Certificate catalog v) : field? (whole cert) "status" = some (.string "proved") := by
  rfl

private theorem status_unsupported (d : Proc) (why) :
    field? (unsupported d why) "status" = some (.string "unsupported") := by rfl

private theorem framed_skip {v : Selection.Validation src linked graph named root}
    (cert : Whole.Certificate catalog v) (d : Proc) : (framed cert d).lookup "sourceProgram" = none := by
  simp only [framed]
  split <;> (first | rfl | split <;> rfl)

/-- The validation performed for the sourceProgram claim. -/
def Reader.ProgramValidated (r : Reader) (graph : Checked) (named : Selection.Names) (q : CheckedProc) : Prop :=
  (q.decl.params.isEmpty && !q.decl.isMethod && q.decl.nativeLeaf.isNone) ∧
  ∃ v, Selection.validate r.src r.input graph named q.decl.name = .ok v ∧
  ∃ cert, Whole.certify r.catalog v = .ok cert

theorem Reader.program_verdict (r : Reader) (graph : Checked) (named : Selection.Names) (q : CheckedProc)
    (checks : ProofReport.EntryChecks graph q.decl.name) (tail : List (String × Value))
    (packet := Lexical.packetCheck r.catalog graph named q.decl.name) :
    verdict? "sourceProgram" (r.claims graph named q checks packet ++ tail) = some (.string "proved") ↔
      r.ProgramValidated graph named q := by
  cases r with
  | mk packageInput catalog src input =>
    simp only [ProgramValidated,claims,verdict?]
    split <;> rename_i concrete
    · cases h : Selection.validate src input graph named q.decl.name with
      | error why => simp +decide [Id.run,List.lookup_append,List.lookup,h,status_unsupported,concrete]
      | ok v =>
        cases hc : Whole.certify catalog v <;>
          simp +decide [Id.run,List.lookup_append,List.lookup,h,hc,framed_skip,status_whole,status_unsupported,concrete]
    · simp +decide [Id.run,List.lookup_append,List.lookup,status_unsupported,concrete]

end Vive.Compiler.Correspondence
