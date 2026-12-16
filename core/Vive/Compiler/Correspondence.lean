-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Expression.Framed
import Vive.Compiler.ProofReport.Fields
import Vive.Compiler.Correspondence.Framed.Certificate
import Vive.Compiler.Correspondence.Framed.TaskDuty.Report
import Vive.Compiler.Correspondence.Tasks.History.Account
import Vive.Compiler.Correspondence.ResidentEdit.Report
import Vive.Compiler.Correspondence.SlicePair.Report
import Vive.Compiler.Correspondence.Reader
import Vive.Compiler.Correspondence.Iteration.Report
import Vive.Compiler.Correspondence.Tables.Report
import Vive.Compiler.Correspondence.Physical.Body
import Vive.Compiler.Correspondence.Move
import Vive.Compiler.Correspondence.Progress
import Vive.Compiler.Correspondence.Scheduling
import Vive.Compiler.Correspondence.Unpack
import Vive.Compiler.ProofReport

/-! Optional translation validation for the actual inputs of a coverage query.
    Keep the entry's source claims separate from the whole graph's link claim. -/
namespace Vive.Compiler.Correspondence
open Core
open JsonOutput (Value object encode)

private def theoremNames (names : List String) := names.map ("Vive.Compiler.Correspondence." ++ ·)

private def proved (names claims assumptions : List String) :=
  ProofReport.proved (theoremNames names) claims assumptions

private def unsupported (d : Proc) (reason : String) :=
  ProofReport.unsupportedAt d.name (some d) none reason

private def wordStages := ["Arithmetic.stages_sound","Arithmetic.divide_sound","Arithmetic.shifts","Arithmetic.shift_guard"]

private def expressions (cert : Expression.Certificate c q) : Value :=
  let pure := cert.body.actions.all Action.pure && q.decl.args.all (·.ty == .word)
  let arithmetic := "Expression.Certificate.run" :: wordStages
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
  proved ([if transitive then "Whole.Certificate.run" else "Frame.Certificate.run","Frame.Order.Valid.prefix","Frame.Order.Valid.returned",
      "Frame.Expansion.operands","Frame.Predicate.Valid.branch","Frame.Expansion.word",
      "Frame.Schedule.action","Frame.Schedule.call"] ++ wordStages)
    ["Each finite history follows the typed source commands in order, including primitive effects, call outcomes and both ordinary exits",
     "Recorded scalar values survive later operand edits. Word tests follow their lexical short-circuit successors or publish the selected word",
     "Word operators use the specified operands, arithmetic mode and refusal continuation, including on loop backedges",
     "Every completed framed execution has a corresponding execution in both directions with the same returned slots or fault, memory and provider state"]
    ["Lexical expansion, primitive operand typing, selected callees and frame arity",
     "The same external provider relation on both executions. A provider may record its trace in its state",
     "Local field transfers, loan cleanup and jumps may intervene. Fuel and fault locations can differ"]

private def ownership (graph : Checked) (root : String) (checks : ProofReport.EntryChecks graph root) : Value :=
  let claims := ["Both ordinary exits meet the authored frame occupancy",
    "Retained unscoped references preserve their value. Typed loans inside an anchored result refer to the declared input"]
  let theorem_ := "Vive.Compiler.Correspondence.Frame.Contract.returned"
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
private def sourceSafety (q : CheckedProc) (checks : ProofReport.EntryChecks graph q.decl.name) : Option Value :=
  let direct := ["Vive.Compiler.Correspondence.Whole.Certificate.safe"]
  let assumptions := ["The sourceProgram assumptions and initially typed, funded resources"]
  let claims := ["Ordinary source returns meet the checked exit. Both returns and faults conserve resources"]
  let proof := match checks.tree with
    | some (.ok (.unwind _)) => "Vive.Compiler.Correspondence.Frame.Ordered.unwinds"
    | _ => "Vive.Compiler.Correspondence.Frame.Ordered.scheduled"
  let ordered := [proof,
    "Vive.Compiler.Correspondence.Frame.Ordered.returned","Vive.Compiler.Correspondence.Frame.Contract.returned"]
  let schedule := ["Every successful scheduler prefix preserves ownership across the task tree and action order in activations with a command interpretation",
    "Release records persist. With byteAuthority, original storage stays backed and writes stay within mutable inputs",
    "A returning entry reaches its authored exit with the declared ownership and exact-root references"]
  -- A literal lookup has a two-step return rule and no authored command sequence.
  let tracked := !Tables.declared q && checks.tree.any (·.isOk)
  if checks.frame.isOk then
    if tracked then some (ProofReport.proved (direct ++ ordered) (claims ++ schedule) assumptions)
    else some (ProofReport.proved direct claims assumptions)
  else if tracked then
    some (ProofReport.conditional ordered schedule (assumptions ++ ["The hostedExecution provider contracts"]))
  else if let some (.ok a) := checks.arena then
    some (a.report ["Vive.Compiler.Correspondence.Frame.Ordered.arena",
      "Vive.Compiler.Correspondence.Frame.Ordered.returned"] schedule assumptions)
  else if checks.hosted.any (·.isOk) then some (ProofReport.conditional direct claims
    (assumptions ++ ["Each provider gives the expected output shapes and balances incoming and outgoing assets"]))
  else none

private def signatureReport (checks : ProofReport.EntryChecks graph root) (physical : Option Frame.Source) : Value :=
  match checks.types with
  | .error e => ProofReport.unsupported graph e.procedure e.pc e.reason
  | .ok _ =>
    let (headers,source) := match physical with
      | none => ([],"Resolved Surface signature and annotated Core control flow")
      | some s =>
        match Physical.sourceOf s.declaration with
        | .shared =>
          (["Physical.Certificate.implementation","Physical.Certificate.ports"],
            "The retained module interface, slot names at the implements site, lexical type scope and annotated Core control flow")
        | .role =>
          (["Physical.Certificate.role","Physical.Certificate.ports"],
            "The elaborated role signature and operand names at the Core binding, lexical type scope and checked control flow")
        | .variant =>
          (["Physical.Certificate.binding","Physical.Certificate.ports"],
            "The generated variant method frame, a binding at the same source site and checked control flow")
        | .zero _ =>
          (["Physical.Certificate.ports"],"The constructor and result type generated by derive zero, and checked control flow")
        | .explicit => (["Physical.Certificate.ports"],"Retained physical header, lexical type scope and annotated Core control flow after expansion and linking")
    let child := physical.any (·.slice?.isSome)
    let headers := if child then "Physical.Certificate.projected" :: headers else headers
    let source := if child then source ++ ". Exclusive slice expansion supplies the child windows" else source
    proved (headers ++ ["Frame.Contract.checkedExit"])
      ["After frame expansion the slot types, entry modes, exit occupancy, loan origins and child windows agree with the checked signature",
       "Every reachable abstract return satisfies that signature and the local disposal obligations"]
      [source, "No concrete execution claim"]

private def commands (q : CheckedProc) (s : Frame.Source) (checked : Result Unit) : Value := Id.run do
  if let .error e := checked then return unsupported q.decl e
  let mapped := s.declaration.words.head? == some "map"
  let origin := if mapped then "Physical.Translation.mapping" else "Physical.Translation.rows"
  let meaning := if mapped then "The retained byte map determines the layouts, traversal order, capture and delegated worker"
    else "The labelled procedure rows belong to the retained declaration at the defining site"
  let scope := if mapped then "Layout decoding, lexical selection of the mapper, the canonical scalar loop and primitive operand resolution"
    else "Linked names and types, primitive operand resolution, dispatch, matched calls and storage grant expansion"
  let scope := if s.slice?.isSome then scope ++ ", including exclusive slice expansion" else scope
  let scope := match Physical.sourceOf s.declaration with
    | .role => scope ++ ", including role and slot elaboration"
    | .variant => scope ++ ", including variant method elaboration"
    | .zero _ => scope ++ ", including derive zero elaboration"
    | _ => scope
  return proved [origin,"Frame.Order.Valid.prefix","Physical.Body.run"]
    [meaning,
     "Their interpretation and the selected graph admit the same completed serial Reference observations",
     "These include the returned slots and ordinary exit, or a fault, and the final memory and provider state"]
    [scope,"The same inputs, execution policy, selected callees and provider oracle. Step counts and fault details are abstracted"]

private def physicalEvaluation (cert : Physical.Certificate owner q) (ctx : Selection.Context) (graph : Checked)
    (bindings : Thunk (Frame.Bindings ctx.linked graph)) : Value := Id.run do
  let kind := cert.source.declaration.words.head?
  if kind == some "table" then
    match cert.lookup q with
    | .error e => return unsupported q.decl e
    | .ok _ =>
      return proved ["Tables.Certificate.read","Tables.Certificate.exec_iff"]
        ["Two Reference instructions return the decoded element at a valid index, or refuse with the original index",
         "Both outcomes preserve memory"]
        ["The selected literal table, its retained declaration and primitive literal decoding",
         "One live input word and at least two Reference steps"]
  return commands q cert.source ((Physical.body cert ctx graph bindings.get).map fun _ => ())

private def sourceClaims (r : Reader) (graph : Checked) (named : Selection.Names)
    (q : CheckedProc) (checks : ProofReport.EntryChecks graph q.decl.name)
    (entry : Option (Σ v : Selection.Validation r.src r.input graph named q.decl.name,
      Option (Whole.Member r.catalog v)) := none)
    (bindings : Thunk (Frame.Bindings r.input graph) := r.bindings graph) : List (String × Value) := Id.run do
  let catalog := r.catalog
  let input := r.input
  let pair := fun e o => [("sourceEvaluation",e),("sourceOwnership",o)]
  let rows := fun sig e o => ("sourceContract",sig) :: pair e o
  let fail := unsupported q.decl
  let surface := fun (s : Frame.Source) (sig : Value) (transitive : Bool) => Id.run do
    let owned := if (Frame.unpack? s q).isSome then
      proved ["Frame.Unpack.run"]
        ["Unpacking transfers the exact field, vacates its container and preserves their declared loan parent",
         "The procedure succeeds with the authored occupancy and unchanged memory"]
        ["Declared input arity and occupancy, the source product holds one value borrowed from its parent",
         "At least two Reference steps"]
      else ownership graph q.decl.name checks
    if let .ok c := s.expression input named then
      if let .ok cert := Expression.certify c q then return rows sig (expressions cert) owned
    if transitive then return rows sig (control true) owned
    match Frame.certify s input graph named q with
    | .ok _ => return rows sig (control false) owned
    | .error e => return rows sig (fail ((Selection.missingData? q.decl).getD e)) owned
  if let some ⟨_, some m⟩ := entry then
    match hit : m.origin with
    | .framed s _ => return surface s (signatureReport checks none) true
    | .physical s =>
      if cmd : s.declaration.words.head? ≠ some "table" then
        let checked := (m.direct hit cmd).map fun _ => ()
        return rows (signatureReport checks (some s)) (commands q s checked) (ownership graph q.decl.name checks)
    | .checked => pure ()
  let symbolic := !q.decl.params.isEmpty
  let bad := fun e => if symbolic then [] else pair (fail e) (fail e)
  let invalid := fun e =>
    let sig := fail e
    if symbolic then [("sourceContract",sig)] else rows sig sig sig
  match catalog q.decl.name with
  | .error e => return bad e
  | .ok (some s) =>
    if let .error e := Frame.contract s q then return invalid e
    let sig := signatureReport checks none
    return if symbolic then [("sourceContract",sig)] else surface s sig false
  | .ok none =>
    match Physical.certify? catalog q with
    | none => return bad Catalog.missingBody
    | some (.error e) => return invalid e
    | some (.ok cert) =>
      let sig := signatureReport checks (some cert.source)
      if symbolic then return [("sourceContract",sig)]
      let evaluation := match entry with
        | none => fail ((Selection.missingData? q.decl).getD "requires a selected link")
        | some ⟨v,_⟩ => physicalEvaluation cert v.context graph bindings
      return rows sig evaluation (ownership graph q.decl.name checks)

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
  let mut generated := 0
  let mut core := #[]
  let mut physical := #[]
  let mut foreign := #[]
  for m in cert.members do
    match m.origin with
    | .framed s _ =>
      if (Framed.retained (some s)).isSome then framed := framed + 1
      else generated := generated + 1
    | .physical _ => physical := physical.push m.chosen.decl.sourceName
    | .checked =>
      if m.actual.decl.nativeLeaf.isSome then foreign := foreign.push m.chosen.decl.sourceName
      else if (Selection.instanceOf named m.proc.decl.name).isNone then generated := generated + 1
      else core := core.push m.chosen.decl.sourceName
  let names := theoremNames ["Whole.Certificate.run","Whole.Certificate.member","Whole.Certificate.framed","Whole.Certificate.physical",
      "Frame.Order.Valid.prefix","Frame.Schedule.action","Frame.Schedule.call","Frame.Expansion.word",
      "Frame.Order.History.callOutcome","Frame.Order.Reply.worker",
      "Frame.Expansion.operands","Frame.Predicate.Valid.branch","Frame.Homes.same_call"]
  let claims := ProofReport.proved (names ++ ["ViveProofs.Exports.Hosted.retained_closed"])
    ["Retained Surface bodies, labelled instructions and byte maps are interpreted together, including recursive and generic instances. Retained literal tables have a checked lookup rule",
     "Each remaining worker has an admitted Core definition, a generated adapter or key recipe, or a declared provider",
     "Every recorded call identifies a refused window preflight or the prepared arguments and restored parents. Local replies have a callee history ending at the declared return",
     "The source and target programs have the same finite outcomes, memory and provider state in both directions"]
    ["Lexical expansion and operand typing in each defining scope, including operators, constants, guards, ABI layouts and expansion of exclusive slice bounds",
     "Decoding of primitive instructions and literals, elaboration of role frames, variant methods and derive zero, and the canonical scalar loop for a byte map",
     "Declared input frames and selected Core originals where the reader has no matching source declaration",
     "Reference semantics with the same provider oracle. Fuel and fault locations may differ"]
  let .object fields := claims | return claims
  return object (fields ++ [("workers",object [
    ("framed",encode framed),("generated",encode generated),
    ("physical",encode physical),("core",encode core),("providers",encode foreign)])])

private def schedule {v : Selection.Validation src linked graph named root}
    (d : Proc) (cert : Whole.Certificate catalog v) : List (String × Value) :=
  let assumptions := ["Source expansion and selection as in sourceProgram. Common inputs, grants, run options and policy",
    "Matching launch decisions and replies from corresponding native leaves, including waits",
    "Observations erase program counters and fault messages"]
  let replay := proved ["Scheduling.stock_equivalent","Scheduling.hosted_equivalent","Scheduling.recording_stock","Scheduling.recording_driven",
    "Scheduling.stock_diverges","Scheduling.hosted_diverges","Scheduling.stock_total","Scheduling.hosted_total",
    "Scheduling.execute_replay","Scheduling.callable_replay","Scheduling.callable_total",
    "Tasks.History.Account.scheduled","Tasks.History.Account.hosted","Tasks.History.Account.executed"]
    ["Every finite Reference schedule in either graph has a schedule in the other with the same actions, worker paths and intermediate states",
     "A tick can be repeated or omitted for unconditional jumps. The ticks of all other actions agree, including waits, cancellation polls and joins",
     "The trace preserves memory, leases, grant and bank state, pending workers, provider state and the first failed visit",
     "In an ordinary completion, a denied launch preserves its inputs and world. Each admitted launch has two interleaved worker histories and one join before the caller resumes",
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
    (cert : Whole.Certificate catalog v) (entry : Proc)
    (bindings : Thunk (Frame.Bindings linked graph)) : List (String × Value) := Id.run do
  unless cert.members.any (fun m => (Framed.retained m.authored).isSome) do return []
  let status := match Framed.certify cert bindings with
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
        "Framed.InvocationPlan.Targets.child",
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
        "Framed.Body.Properties.child_assignment","Framed.Indexed.Edits.Child.Dispatch.observed",
        "Framed.Body.Properties.serial_nested","Framed.Indexed.Edits.Nested.Performed.authored","Framed.Indexed.Edits.Nested.Performed.named_result",
        "Framed.Indexed.Edits.Nested.Outcome.accepted","Framed.Indexed.Edits.Nested.Outcome.others","Framed.Indexed.Edits.Nested.Outcome.refused",
        "Framed.pair_recorded","Framed.Body.Properties.serial_callbacks","Framed.PairCall.Presents.split","Framed.PairCall.Presents.ranges","Framed.PairCall.Presents.window",
        "SlicePair.Header.input","SlicePair.Selected.invocation","SlicePair.Request.grant_iff","SlicePair.Input.granted",
        "Framed.editor_recorded","Framed.EditCall.Dispatch.prepare","Framed.EditCall.Dispatch.returns",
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
         "At each recorded logical call, the worker receives each unmarked word and declared nominal word field at its formal position. Its ordered lexical read supplies the value directly or through a reference to that value",
         "A worker receives a shared reference to a value exactly when the written path selects that value at the loan’s lexical read, following declared fields through opened slots or record values in the same history as scalar arguments",
         "At a consuming logical call, every explicit loan has a concrete acquisition of the same value as its lexical read. Each existing component of its source slot stays accessible throughout the suffix from that acquisition, including moves between enclosing records and their separate field slots",
         "During each explicit shared loan, all explicit edit or move arguments of recorded logical calls use a different root or diverge at a field. This holds through the consuming call, for both lexical names and instantiated ordinals",
         "A reference formal that implicitly borrows an owner is checked against the exact place and field path. A byte literal argument keeps its uncut descriptor and its contents",
         "Each direct edit or move, including an opened field, passes its invocation-time contents to the declared formal. The same place then receives its last corresponding reply value or vacancy",
         "Each recorded sequence grant in a logical call has a descriptor in the selected parameter slot. The descriptor either occupies the named place directly or comes from a successful acquisition whose source is that place or its projected reference. For an indexed grant, the earlier visits identify each written subscript and member in order. Applying those selectors to the original receiver gives the unique value from which the descriptor was issued. Shared octets retain their immutable image. An element loan encodes the selected storage in a fresh region. A slice selects its requested range in the original backing. Explicit bounds have ordered visits with the same coordinate values in the present call. A prepared worker receives the descriptor or the exact chosen window at the declared parameter position. Window returns restore the parent descriptor. On every path after a consuming call that returns from the enclosing procedure, a materialized loan has a matching retirement after the call. An editable lender decodes the region into its original place. A shared lender keeps its contents at retirement",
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
         "For an assignment through an exclusive child, the selected adapter receives the common owner, that child's bounds, the saved indices and the replacement. Its handler implements the remaining path of the same assignment. Both adapter exits match the lexical continuations",
         "A nested typed exchange in an owned container uses its written fields and saved indices to select one path through arrays, buffers, sparse tables and cells. Under the same serial conditions it succeeds exactly when the path exists and each buffer cursor admits its index. For buffer lengths that fit in a word, presence alone suffices. Success writes the replacement, displaces the old leaf and preserves disjoint paths. Refusal preserves the storage and replacement as they stood after evaluation. Either exit restores each borrowed row to its original position and resumes the corresponding continuation",
         "Under the same serial conditions, one reached caller prefix accounts for each recorded resident edit and child grant at that position. If an adapter refuses before handler entry, it releases the transferred inputs omitted by its refusal mask in reverse formal order. It preserves the remaining inputs and provider state. With no releases, memory is unchanged",
         "A child grant supplies the named buffer or current child, an offset and count, one split cut or four range endpoints, and the remaining operands in order. For a representable backing length and valid parent, success gives the handler the exact requested window or disjoint pair. Both ordinary replies publish the revised backing and state with the original coordinates. A fault propagates its reason and final states",
         "A resident edit supplies the named owner, any child bounds, the relative index and the supplied or forwarded state, including hoisted literals. Linked method bindings select the handler for the written type arguments. With representable length, valid child bounds and an accurate sparse count, the adapter invokes the handler once for a present resident. Either ordinary reply reinstalls the returned resident and state before resuming the caller. A handler fault unwinds the caller",
         "At a written buffer.repeat under the same serial conditions the selected call supplies the named destination, count and seed in order. Its single allocation request determines the returned memory and status. Success sets only the destination to a full buffer of that many copies. Refusal preserves the complete caller frame. The worker takes at most three Reference instructions",
         "Each nonempty logical return or fail with one operand per declared destination has ordered evaluation and publication prefixes carrying its final named results",
         "The interpretation preserves both exits, faults, final memory and provider state across linked calls"]
        ["Retained tokens after lexing, indentation, family and static expansion, with the original lexical declarations and imports",
         "Expression parsing, types, record layouts and named Core primitive resolution",
         "Other definitions retain the sourceProgram interpretation, including generated wrappers and Core providers",
         "Reference execution under the same run policy and provider oracle, with instruction counts and fault locations abstracted"]
    | .error e => unsupported entry e
  return [("sourceFramed",status)]

def Reader.claims (reader : Reader) (graph : Checked) (named : Selection.Names) (q : CheckedProc)
    (checks : ProofReport.EntryChecks graph q.decl.name) : List (String × Value) := Id.run do
  unless q.decl.params.isEmpty && !q.decl.isMethod && q.decl.nativeLeaf.isNone do
    let no := unsupported q.decl "requires a concrete local procedure"
    let contract := if q.decl.isMethod || q.decl.nativeLeaf.isSome then [] else
      sourceClaims reader graph named q checks
    return [("sourceEvaluation",no),("sourceOwnership",no),("selectedLink",no),("sourceProgram",no)] ++ contract
  let scheduled := graph.procs.any (fun body => Parallel.hasGate body || Capabilities.usesSchedule body)
  let selection := Selection.validate reader.src reader.input graph named q.decl.name
  let bindings := reader.bindings graph
  let report_ := fun link program (extra : Option (List (String × Value))) entry =>
    [("selectedLink",link),("sourceProgram",program)] ++
      (if scheduled then extra.getD [("sourceSchedule",program),("sourceInterleaving",program)] else []) ++
      sourceClaims reader graph named q checks entry bindings ++
      Tables.report (fun n => (reader.catalog.publisher n).tables) graph named q.decl.name
  match selection with
  | .error e => return report_ (unsupported q.decl e) (unsupported q.decl e) none none
  | .ok validation =>
    match Whole.certify reader.catalog validation bindings with
    | .error e => return report_ (selected reader.packageInput) (unsupported q.decl e) none (some ⟨validation,none⟩)
    | .ok cert =>
      let extra := if scheduled then some (schedule q.decl cert) else none
      let member := cert.members.find? fun m => m.proc.decl.name == q.decl.name
      let retained := member.any fun m => !(m.origin matches .checked)
      let safe := if retained then (sourceSafety q checks).toList.map ("sourceSafety", ·) else []
      return framed cert q.decl bindings ++ report_ (selected reader.packageInput) (whole cert) extra (some ⟨validation,member⟩) ++ safe ++
        Iteration.report cert ++ ResidentEdit.report cert ++ SlicePair.report cert ++ Framed.TaskDuty.report cert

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
    (cert : Whole.Certificate catalog v) (d : Proc) (bindings : Thunk (Frame.Bindings linked graph)) :
    (framed cert d bindings).lookup "sourceProgram" = none := by
  simp only [framed]
  split <;> (first | rfl | split <;> rfl)

theorem Reader.program_verdict (r : Reader) (graph : Checked) (named : Selection.Names) (q : CheckedProc)
    (checks : ProofReport.EntryChecks graph q.decl.name) (tail : List (String × Value)) :
    verdict? "sourceProgram" (r.claims graph named q checks ++ tail) = some (.string "proved") ↔
      r.ProgramValidated graph named q := by
  have shared : r.bindings graph = Frame.Bindings.prepare r.input graph :=
    Thunk.ext (r.bindings graph).get.unique
  simp only [ProgramValidated,claims,verdict?,shared]
  split <;> rename_i concrete
  · cases h : Selection.validate r.src r.input graph named q.decl.name with
    | error why => simp +decide [Id.run,List.lookup_append,List.lookup,h,status_unsupported,concrete]
    | ok v =>
      cases hc : Whole.certify r.catalog v <;>
        simp +decide [Id.run,List.lookup_append,List.lookup,h,hc,framed_skip,status_whole,status_unsupported,concrete]
  · simp +decide [Id.run,List.lookup_append,List.lookup,status_unsupported,concrete]

end Vive.Compiler.Correspondence
