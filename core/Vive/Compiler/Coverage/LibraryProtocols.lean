-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Claims
import Vive.Core.Declarations.Linked
import Vive.Core.DeferredIndex
import Vive.Core.Reference.Library.Protocols
import Vive.C.Sync.Cancel.History
import Vive.C.Sync.Joined.Public

/-! Check source-library protocols in the selected graph. Each
    instance names the body and the bindings to which its claim applies. -/
namespace Vive.Compiler.Coverage

open Core ProofReport
open Reference.Library.Protocols (Instance)
open Reference.Library.ReadJobs (Client)
open Reference.Library.Dialogue (Script)
open JsonOutput (Value encode object)

private structure Details where
  targets : List String
  theorems : List String
  claims : List String
  assumptions : List String

private def workerClaim : Client → String
  | .readStart => "A successful start packs the handle returned by vw_start. Refusal leaves its destination vacant"
  | .readCancel => "An acknowledged cancellation transfers the same handle to the cancelling phase. Refusal restores it to the reading phase"
  | .readJoin => "Join consumes its handle on either reply. Success publishes the response's kind and value"
  | .cancelAndJoin => "Both cancellation replies lead to one join of the original handle, which can still supply a read"
  | .readJobs => "The two-job client joins each started handle in start order, including when the second start or first join refuses. Success publishes both corresponding pairs"

private def atomicSupply := [
  "For the parsed runtime, supply active C definitions accepted by Vive.C.Sync.Atomic.Checked. The modeled primitives execute at a linearized order, with unsigned 64-bit size_t and pointer handles, fresh nonzero allocation or failure, live borrowed handles and representable reference counts"]

private def atomic (op : C.Sync.Atomic.Op) : Details :=
  let ns := "Vive.C.Sync.Atomic."
  ⟨[op.symbol],["Public.correct","Checked.refines","Checked.seqCst","Checked.exchange","Checked.final_release"].map (ns ++ ·),
    ["The source wrapper returns with the status, word slots and state transition of the corresponding parsed atomic C operation. This holds for every admitted input at every sufficiently large instruction budget",
     "Value accesses use sequential consistency. Each update and strong compare-exchange publishes the previous word. Release frees exactly the last reference"],
    atomicSupply⟩

private def cancellationClaim : Reference.Library.Cancellation.Operation → String
  | .create => "One atomic creation with initial value zero. Success returns a token with the supplied identity"
  | .clone => "One clone of the token's atomic handle. Both resulting tokens carry that handle"
  | .request => "One atomic store of one on the token's handle. The token keeps its identity"
  | .requested => "One atomic load on the token's handle supplies the requested flag"
  | .check => "One atomic load on the token's handle. Check succeeds exactly when the loaded value is zero, retaining the token on both outcomes"
  | .release => "One atomic release consumes the token on return"

private def targets (p : Checked) : Script → List String
  | .done .. => []
  | .branch _ y n => (targets p y ++ targets p n).eraseDups
  | .call name _ _ y n =>
    let label := match name with
      | .primitive op => reprStr op
      | .external symbol => symbol
      | .procedure n => ((p.findProc? n).map (·.decl.sourceName)).getD n
    (label :: targets p y ++ targets p n).eraseDups

private def pthreadSupply := [
  "For the supplied C runtime, active definitions satisfy Vive.C.Sync.Runtime.Installed. The interpreter models valid handle operations, fresh allocation or failure, 64-bit counts, C11 atomic operations, mutex ownership and whole descriptor transfers. The actor corresponds to the invoking thread. A zero observed by close is current by unique root ownership and C11 coherence"]

private def handshake (s : C.Sync.Joined.Certificate p q) : Details :=
  let ns := "Vive.C.Sync.Joined."
  let c := s.config
  ⟨[s.launch.signal.op.method.name,s.launch.left.decl.sourceName,s.launch.right.decl.sourceName,s.launch.worker.cleanup.method.name],
    ["Certificate.exact_","Plan.result","Journal.ordered","Exact.word"].map (ns ++ ·),
    ["A failed allocation refuses. Failure of the second allocation releases the first. An unstarted launch returns zero. Every completed schedule restores both physical provider tables",
     s!"On a completed launch the first increment takes the count from {s.seed} to {c.start}. The winning compare-exchange writes {c.goal} before signalling the token. The next set-token read selects failure cleanup, which increments by {c.cleanup} and releases the worker's clone",
     s!"The parent reads and returns {c.final_} after the join, then retires both pairs of handles. Removing failed comparisons and clear-token reads from the actor log leaves exactly seven ordered operations"],
    atomicSupply⟩

private def nativeTask (p : Checked) (method : String) (info : Details) : Details :=
  if C.Sync.Runtime.Profiles p then
    let goal := "Vive.C.Sync.Runtime.Installed."
    let restored := if method == "group" then [] else [
      "The client restores its complete physical atomic and shared allocation tables when the initial shared table is unlocked"]
    {info with
      theorems := info.theorems ++ [goal ++ "service",goal ++ method]
      claims := info.claims ++ [
        "The parsed pthread and atomic provider supplies the group's raw contract at every answered call. The same result claims hold for each completed hosted schedule with this provider"] ++ restored
      assumptions := info.assumptions ++ pthreadSupply}
  else info

private def sharedSupply := ["Shared providers publish through the selected ABI, confine memory edits to mutable byte arguments and implement the typed bank's transfer law. Receiving operations require any ready cell at the key to contain a one-element buffer"] ++ pthreadSupply

private def shared (p : Checked) (q : CheckedProc) (called : List String) : Details :=
  let ns := "Vive.Core.Reference.Library.SharedCell.Edit."
  match Reference.Library.SharedCell.Edit.link? p q with
  | some linked =>
    let targets := ["vv_shared_lock",linked.editor.proc.decl.sourceName,"vv_shared_unlock"]
    let claims := ["The blocking lock extracts the resident payload. The selected editor receives this value and the context, then the blocking unlock stores the edited value under the original identity",
      "On both editor exits the share keeps its original handle. The caller receives the context and status actually returned by the editor"]
    let supplied := sharedSupply
    if (Reference.Library.SharedCell.Edit.verify? p.declarations linked).isSome then
      ⟨targets,[ns ++ "Verified.returns",ns ++ "Verified.recorded",ns ++ "Verified.editor_iff",ns ++ "Verified.update","Vive.C.Sync.Runtime.Installed.edit"],
       claims ++ ["The editor runs as an ordinary isolated Reference call and determines the final Reference memory. All other bank entries retain their contents. The raw transcript consists exactly of lock refusals and one acquisition, then unlock refusals and one release"],
       supplied ++ ["The caller's context and the actual resident payload satisfy the editor's declared input layout"]⟩
    else
      ⟨targets,[ns ++ "Linked.behavior"],claims,
        supplied ++ ["The editor returns live context and payload slots on the reached inputs"]⟩
  | none =>
    ⟨called,["Vive.Core.Reference.Library.SharedEdit.shared_with"],
      ["The wrapper locks once, calls the selected editor on the context and payload, then unlocks with the same guard and the edited payload on either result",
       "It forwards the editor's result and updated context along with the handle returned by unlock"],
      ["Live share and context inputs. Lock supplies a guard and payload. The editor returns both context and payload on both exits. Unlock consumes the guard and payload and returns the share. These calls are fault-free on the reached inputs"]⟩

private def details (p : Checked) (instance_ : Instance p q) : Details :=
  let called := targets p instance_.script
  match instance_ with
  | .cancellation op _ =>
    let ns := "Vive.Core.Reference.Library.Cancellation."
    ⟨called,[ns ++ "Operation.recorded",ns ++ "Operation.effect",ns ++ "Uses.history",
             ns ++ "History.balance",ns ++ "History.monotone",ns ++ "check_after_request",
             "Vive.C.Sync.Cancel.correct","Vive.C.Sync.Cancel.Invocations.replay","Vive.C.Sync.Cancel.requested"],
      [cancellationClaim op, "In a sequence of token operations, each reference is accounted for. After a request every surviving clone observes one and its check returns refusal",
       "An admitted sequence through the parsed C runtime produces exactly such a registry history, with the corresponding statuses and source frames"],
      ["The logical ABI stages the declared word outputs. For the history claims, the provider implements fresh creation, reference counting and atomic loads and stores in one order. A surviving token addresses the same cell throughout"] ++ atomicSupply⟩
  | .shared .. => shared p q called
  | .construction .. =>
    ⟨called,["Vive.Core.Reference.Library.Construction.publish_or_discard"],
      ["The wrapper invokes the selected publisher once. It forwards its result on success. On refusal it calls the disposer once with the actual returned draft, then returns refusal"],
      ["A live draft and a vacant result. The publisher returns one result on success or a live draft on refusal. The disposer consumes its draft on either ordinary exit. Both selected bindings are fault-free on these invocations"]⟩
  | .worker role _ =>
    let supplied := ["The logical native ABI commit stages a word in each declared live worker output"]
    let issued := ["Vive.Core.Reference.Library.ReadJobs.Client.recorded",
                   "Vive.Core.Reference.Library.Dialogue.Implements.external"]
    if role = .readJobs then
      ⟨called,issued ++ ["Vive.Core.Reference.Library.ReadJobs.read_jobs",
                         "Vive.Core.Reference.Library.ReadJobs.read_jobs_return"],
       [workerClaim role, "Given the worker lifecycle contract, both exits restore the host's outstanding reads and every issued handle is joined once"],
       supplied ++ ["For the host inventory and result claims, start issues a fresh handle, cancellation retains that reservation, and join retires it on either reply with data for the corresponding job"]⟩
    else ⟨called,issued,[workerClaim role],supplied⟩

private def transferClaim : Reference.Library.SharedCell.Operation → String
  | .lock true => "A blocking lock retries refusals on the same handle. It returns the resident payload with the original identity and its empty buffer in the guard"
  | .lock false => "Try-lock calls the provider once. A held or closed cell returns refusal and restores the share. Success returns the resident payload and guard"
  | .unlock => "Unlock fills the guard's buffer with the given payload and retries until the provider accepts it. The cell is ready with that value and the share has its original identity"
  | .close => "Successful close returns the resident payload, retires its buffer slot and closes the cell. Refusal restores the root"
  | .retain => "One acquire request returns a second handle with the same identity. The original handle and the bank payload are retained"
  | .release => "One release request consumes the handle. The logical bank payload is retained"

private def transfers (c : Reference.Library.SharedCell.Handler p q) : Details :=
  let ns := "Vive.Core.Reference.Library.SharedCell."
  ⟨[c.operation.symbol],[ns ++ "Binding.returns",ns ++ "Binding.recorded",ns ++ "Binding.memory",
       "Vive.C.Sync.Runtime.Installed.method","Vive.C.Sync.Runtime.Installed.direct","Vive.C.Sync.Shared.Ordering.Lifetime.acquires"],
    [transferClaim c.operation, "Every completed call corresponds to the exact raw transcript, including the number of retries and their operands. The Reference memory effect is the retirement of one reserved element on successful close"],
    sharedSupply⟩

private def created : Details :=
  let ns := "Vive.Core.Reference.Library.SharedCell.Creation.Certificate."
  ⟨["vv_shared_new"],[ns ++ "recorded",ns ++ "returns",ns ++ "balance","Vive.C.Sync.Runtime.Installed.creation"],
    ["Allocation denial leaves the item with the caller. If allocation succeeds, one request offers its one-element buffer to the creation provider",
     "Provider refusal recovers the original item. Success transfers the buffer to a fresh key, returning a root and share with that identity",
     "The entire Reference memory effect is one allocation attempt and, on successful creation, one retained element"],sharedSupply⟩

open Reference.Library

private abbrev CheckedPair (p : Checked) (q : CheckedProc) :=
  (pair : TaskPair.Pair p q) × Option (TaskPair.Cooperative.Linked pair)

private def taskPair (pair : Option (CheckedPair p q)) : Result Details := do
  let some ⟨c,cooperative⟩ := pair
    | throw "the pair needs checked token clone and release wrappers, disjoint worker calls, and matching success/error layouts in both attempts"
  let ns := "Vive.Core.Reference.Library.TaskPair."
  let targets := [c.share.proc,c.release.proc,c.left.proc,c.right.proc,c.left.run_.method.proc,c.right.run_.method.proc]
  let basic : Details := ⟨targets.map (·.decl.sourceName),
    (["Pair.executed","Pair.journal","Attempt.responded"] : List String).map (ns ++ ·),
    ["A refused fork restores both jobs and releases the cloned token",
     "A completed fork calls each selected task with its own job and the shared token, then publishes each callback’s exact tagged result. A failing task signals the token it returns",
     "The parent releases the token returned by the right task and returns the left task’s token. The journal records the selected interleaving of both attempts"],
    ["The native atomic wrappers publish their declared ABI replies. Each completed callback consumes its job and returns a cancellation handle with its selected success or error value"]⟩
  let some linked := cooperative | return basic
  let means := ["Linked.executed","Primary.run","Closure.run","Poll.ran","Checks.trigger"]
  return {basic with
    theorems := basic.theorems ++ means.map (ns ++ "Cooperative." ++ ·)
    claims := basic.claims ++ [
      s!"The left task returns its original word record, failing exactly on zero. The right task returns {linked.right.poll.hit} on a nonzero capture or fails with {linked.right.poll.miss} after observing a set token on a zero capture",
      "For a completed wait on a clear token the journal consists of clear loads, the left error signal, a load of one and the right error signal, all between clone and release",
      "The pair restores memory, all token reference counts and other token values. A failure from either launched callback sets the token to one"]
    assumptions := [
      "The token is live and both jobs are one-word records. At reached requests the provider stages its declared ABI replies and performs their atomic registry changes. Replies preserve caller memory and suspensions preserve the token registry"] }

private def pairClient (f : Reference.Library.TaskPair.Client.Plan p q) : Details :=
  let methods := [f.methods.create.proc,f.methods.call.proc,f.methods.release.proc]
  ⟨methods.map (·.decl.sourceName),["Vive.Core.Reference.Library.TaskPair.Client.Plan.executed"],
    ["The scalar client returns failure when token creation refuses. If the worker launch refuses, it returns the original input as a success",
     s!"After both workers return, the client succeeds with {f.values.extra + f.values.miss} for zero input, or the input plus {f.values.hit} modulo 2^64 for nonzero input",
     "Every return restores the original memory and token registry, including when the sibling signals the temporary token"],
    ["At reached requests the provider stages its declared ABI replies, performs the atomic registry transitions and preserves memory. Suspensions preserve the registry"]⟩

private def repeated (t : Reference.Library.TaskGroup.Repeated.Plan p q) (info : Details) : Details :=
  let ns := "Vive.Core.Reference.Library.TaskGroup.Repeated."
  let op := match t.step with
    | .ref (.bin .mul (.bin .xor (.var .current) (.bin .shr (.var .current) (.lit shift))) (.lit factor)) =>
      s!"the update x ↦ (x XOR (x >> {shift % 64})) × {factor} modulo 2^64"
    | _ => "the scalar update selected from the task’s loop"
  { info with
    theorems := info.theorems ++ ["Plan.returns","Linked.valid","Linked.executed"].map (ns ++ ·)
    claims := info.claims ++ [
      s!"On a two-word job (x,n), the task applies {op} n times. It always returns success within {t.cost 0} steps for zero rounds or {t.cost 1} + {t.next.cost.fixed} × (n − 1) steps for positive n",
      "For a clear token and an array of these jobs, every successful hosted group returns all corresponding iterates in original order, an empty queue and the original provider store. The job shape satisfies the callback layout by construction"] }

private def preserving (t : Reference.Library.TaskGroup.Preserving.Plan p q) (info : Details) : Details :=
  let ns := "Vive.Core.Reference.Library.TaskGroup.Preserving."
  { info with
    theorems := info.theorems ++ ["Plan.returns","Plan.portion","Linked.executed","reassemble"].map (ns ++ ·)
    claims := info.claims ++ [
      s!"The task returns its original one-word job record. The error exit occurs exactly on {t.bad}. Its checked paths take at most {max (t.path true).cost.fixed (t.path false).cost.fixed} machine steps",
      "On any successful group each input record appears exactly once at its original index across the remaining queue and the tagged result array. Combining them recovers the original array for every schedule",
      s!"A live token ends set exactly when it started set or the jobs include {t.bad}. An initially set token preserves the entire queue. A newly set token has an error from a matching job in the processed suffix"] }

private def borrowed {k : Reference.Library.BorrowedCallback.Kind} (plan : Reference.Library.BorrowedCallback.Plan k src p q) : Details :=
  let ns := "Vive.Core.Reference.Library.BorrowedCallback."
  let response := match k with
    | .read => "Each actual callback returns the word field of the borrowed receiver for every supplied item"
    | .weigh => "The callback returns the receiver bias plus the row key times the first word of the supplied slice, modulo 2^64. An empty slice refuses"
  ⟨[plan.root.visit.call.callee.decl.sourceName,plan.binding.proc.decl.sourceName],
    ["Handler.runs","Handler.journal","Plan.replay","Plan.once"].map (ns ++ ·),
    [response,"The receiver, borrowed payloads and memory are preserved. The host may choose each subsequent invocation and its final result from the status and visible output of previous callbacks",
     "The enclosing client returns the host’s final result and retains the original arguments. Its journal lists precisely the requests and replies of the supplied dialogue"],
    ["A synchronous finite provider dialogue with the declared borrowed inputs. A one-call forwarding provider makes the callback’s reply the public result"]⟩

private def lineCancel (s : Reference.Library.VisitLines.Cancel.Plan src p q) : Details :=
  let ns := "Vive.Core.Reference.Library.VisitLines.Cancel."
  ⟨[s.root.visit.call.callee.decl.sourceName,s.binding.proc.decl.sourceName,s.trigger.worker.decl.sourceName],
    ["Trigger.exec","Plan.ordinary","Plan.fault","Plan.blank","Plan.raised","Plan.replay"].map (ns ++ ·),
    ["An empty byte view makes no callback and the public client succeeds with zero",
     "A nonempty view invokes the selected handler at its first line. Within two instructions the handler faults. Its diagnostic propagates through the public caller, with exactly one callback event and all memory preserved",
     s!"The caller returns {s.fallback} for an ordinary provider refusal. A callback fault bypasses that refusal branch"],
    ["The foreign provider follows the synchronous visit_lines scan with its selected receiver, original view and staged output, reporting a callback fault through the exceptional channel"]⟩

private def lineScore (s : Reference.Library.VisitLines.Score.Plan src p q) : Details :=
  let ns := "Vive.Core.Reference.Library.VisitLines."
  ⟨[s.root.visit.call.callee.decl.sourceName,s.binding.proc.decl.sourceName],
    ["split","Partition.position","backed","selected","Score.Handler.scanned","Score.Plan.replay","Score.accepts",
      "Score.nth","Score.rejected"].map (ns ++ ·),
    ["The synchronous line model visits LF-free windows in source order. Empty input gives zero calls. A trailing LF terminates its current line, and consecutive LF bytes yield empty lines",
     s!"The selected callback starts the row counter at {s.config.first}, increments it by {s.config.step} for each accepted line and returns its length times the new counter modulo 2^64. The whole caller returns the sum of these weights plus the final counter",
     "The first line longer than the limit refuses before updating its receiver. The trace ends there and the caller returns failure with its original inputs. Both ordinary exits preserve memory",
     "The checked reference driver terminates and its trace contains the exact callback receiver, window, reply and weight at each turn"],
    ["The payload is a backed byte view with a word-representable length. The foreign provider follows the synchronous visit_lines scan and staged publication model"]⟩

private def aggregate (s : Reference.Library.TaskGroup.Aggregate.Plan src p q) : Details :=
  let ns := "Vive.Core.Reference.Library.TaskGroup.Aggregate."
  let c := s.c
  let jobs := [s.f.fresh.method.proc,s.f.signal.method.proc,s.f.submit.proc,s.f.query.method.proc,s.f.release.method.proc]
  let info : Details := ⟨jobs.map (·.decl.sourceName),
    ["Plan.executed","Read.finish","Drain.result","Request.same"].map (ns ++ ·),
    [s!"The public caller creates {c.count} one-based job identifiers. Input {c.selector} replaces the identifier at zero-based index {c.position} with {c.value}. Input {c.stop} signals the token before dispatch",
     "Each public success sums every original identifier times its one-based position modulo 2^64 across the returned table and remaining queue. The result is independent of the division between them",
     s!"A completed group adds {c.count} for a prior signal. A refused group adds {c.offset}. Either path adds {c.penalty} for a set token. The token becomes set exactly on prior cancellation or when a successful group includes a job with identifier {c.bad}",
     "On token creation or input allocation refusal the caller returns failure with its original inputs. All returns restore the provider store and held capacity"],
    ["The reached shared-cell and atomic operations obey the group’s raw ABI, storage and publication contracts, and suspensions preserve the provider store. Preservation of prior arena entries requires a fresh arena identity"]⟩
  if c = Reference.Library.TaskGroup.Aggregate.sync then
    {info with
      theorems := info.theorems ++ [ns ++ "Answer.sync_value"]
      claims := info.claims ++ [
        "For inputs 1, 2 and all other values the public count after a successful group is 304, 394 and 285 respectively. After a group refusal the corresponding counts are 1204, 1385 and 1285"] }
  else info

private def checksum (s : Reference.Library.TaskGroup.Checksum.Plan src p q) : Details :=
  let f := s.methods
  let jobs := [f.fresh.method.proc,f.submit.proc,f.linked.group_.methods.dispatch.lane.method.proc,f.release.method.proc]
  ⟨jobs.map (·.decl.sourceName),["Vive.Core.Reference.Library.TaskGroup.Checksum.Plan.executed"],
    ["For n jobs and r rounds, a successful public call returns the sum over 1 ≤ i ≤ n of i times the task’s r-round result on seed i, modulo 2^64, for every worker schedule and launch policy",
     "Every return restores the caller’s provider store and held capacity. Success requires a nonzero worker count. A nonempty success consumes three allocation attempts and one arena identity, and an empty success consumes neither. Failure returns the original inputs after at most three allocation attempts"],
    ["The reached shared-cell and atomic operations obey the group’s raw ABI, storage and publication contracts, and suspensions preserve the provider store. Preservation of prior arena entries requires a fresh arena identity"]⟩

open Reference.Library.TaskGroup

private abbrev CheckedGroup (src : Program) (p : Checked) (q : CheckedProc) :=
  (l : Group.Linked src p q) × Option (Scheduled.Public.Plan l)

private structure Binding (src : Program) (p : Checked) where
  proc : CheckedProc
  group : Thunk (Option (CheckedGroup src p proc))
  pair : Thunk (Option (CheckedPair p proc))

private def binding (src : Program) (p : Checked) (q : CheckedProc) : Binding src p where
  proc := q
  group := deferredIndex fun _ =>
    (Group.link? src p q).map fun l => ⟨l, Scheduled.Public.plan? l⟩
  pair := deferredIndex fun _ =>
    (TaskPair.pair? p q).map fun c => ⟨c, TaskPair.Cooperative.link? c⟩

private def complete? {β : α → Type} (make : (a : α) → β a → γ)
    (checked : Option ((a : α) × Option (β a))) : Option γ := do
  let ⟨base,extra⟩ ← checked
  return make base (←extra)

/-- A client and the task's own row share the check of the exact resolved body. -/
private def resolve? {κ : CheckedProc → Type} (bindings : List (Binding src p))
    (order : bindings.map Binding.proc = p.procs) (read : (b : Binding src p) → Option (κ b.proc))
    (m : Dialogue.Method p dst) : Option (κ m.proc) :=
  match h : findDecl? bindings (·.proc.decl.name) m.name with
  | none => none
  | some b =>
    have same : b.proc = m.proc := by
      have found := m.found
      rw [Reference.Machine.findProc, Checked.findProc?, ← order, findDecl?_eq, List.find?_map] at found
      rw [findDecl?_eq] at h
      simp only [Function.comp_def, h] at found
      exact Except.ok.inj found
    same ▸ read b

private def taskClient? (bindings : List (Binding src p)) (order : bindings.map Binding.proc = p.procs)
    (q : CheckedProc) (calls : Dialogue.Callees) : Option Details :=
  let group : Caller src p q := ⟨calls, resolve? bindings order fun b =>
    complete? Scheduled.Public.Certificate.mk b.group.get⟩
  if let some s := Aggregate.select? src p q group then some (nativeTask p "aggregate" (aggregate s))
  else if let some s := Checksum.select? src p q group then some (nativeTask p "checksum" (checksum s))
  else
    let pair : TaskPair.Client.Caller p q := ⟨calls, resolve? bindings order fun b =>
      complete? TaskPair.Cooperative.Certificate.mk b.pair.get⟩
    (TaskPair.Client.select? p q pair).map pairClient

private def client? (bindings : List (Binding src p)) (order : bindings.map Binding.proc = p.procs)
    (q : CheckedProc) : Option Details :=
  let calls := Dialogue.callees p q
  if let some s := Reference.Library.BorrowedCallback.select? .weigh src p q calls then some (borrowed s)
  else if let some s := Reference.Library.BorrowedCallback.select? .read src p q calls then some (borrowed s)
  else if let some s := Reference.Library.VisitLines.Cancel.select? src p q calls then some (lineCancel s)
  else if let some s := Reference.Library.VisitLines.Score.select? src p q calls then some (lineScore s)
  else taskClient? bindings order q calls

private def taskGroup (p : Checked) (group : Option (CheckedGroup src p q)) : Result Details := do
  let some ⟨l,hosted⟩ := group
    | throw "the group needs the checked allocation, dispatch and recovery paths, matching cell types and an isolated ordinary task with a certified exit layout and no destination operations"
  let ns := "Vive.Core.Reference.Library.TaskGroup."
  let methods := [l.query.proc,l.create.proc,l.workers.proc,l.dispatch.method.proc,l.dispatch.lane.method.proc,l.recover.proc]
  let serial : Details := ⟨methods.map (·.decl.sourceName),
    (["Group.Linked.trace","Group.Linked.executed","Group.Outcome.success","Group.Outcome.failure",
      "Group.Outcome.handles","Group.Outcome.tokens","Group.Outcome.arenas","Group.Linked.balance","Group.Linked.finalized",
      "Workers.Linked.agree","Lane.History.position","Lane.History.error","Lane.History.complete",
      "Recovery.Linked.recorded"] : List String).map (ns ++ ·),
    ["On a completed serial group, success returns the original unstarted prefix and a slots array of the original length. Its occupied suffix holds each consumed job’s own tagged callback result in original index order",
     "A preexisting request prevents every claim. In serial execution, a task failure requests cancellation and is the final callback. An uncancelled successful group consumes all jobs",
     "Each recursive dispatcher balances its child handles on both launch outcomes. Recovery releases the queue share and retries close until the original key returns the residual jobs",
     "Either exit restores the host’s shared bank, share counts and token reference counts. Refusal restores the original arguments and memory apart from at most two allocation attempts",
     "The group accounts for every owner, host handle and unit of capacity through the callbacks. Valid inputs leave valid outputs and append-only destructor receipts"],
    ["The job count is representable as a word and each job satisfies the selected task’s input layout. The caller supplies a live cancellation token with bits zero or one",
     "Shared and atomic providers stage their declared ABI replies, honor their typed cell, reference count and atomic flag transitions, and preserve the other stores. Creation starts with one share on a fresh cell. Arena restoration assumes a fresh allocation identity",
     "Capacity accounting requires funding the input frame. Identity uniqueness requires an initially valid ownership inventory"]⟩
  if let some plan := hosted then
    let scheduled := ["Public.Plan.output","Public.Report.success","Public.Report.storage","Public.Report.arenas",
      "Team.settles","Settlement.order","Settlement.after_signal","Public.Contract.service",
      "Public.Report.refines","Public.Partition.cancelled","Public.Complete.store","Public.Complete.value"]
    let info := {serial with
      theorems := serial.theorems ++ scheduled.map (ns ++ "Scheduled." ++ ·)
      claims := serial.claims ++ [
        "For every ordinary hosted return under arbitrary worker visits and launch refusals, success returns the unstarted prefix and an indexed suffix with the exact standalone result for each original job. The flag is set exactly when initially set or a task failed",
        "Claims descend by original index. At most one job can be claimed after a failure signals cancellation. All outstanding tickets are filled before the group returns",
        "Either return restores the shared bank, reference counts and other storage. Success retains exactly the capacity of the indexed result",
        "All successful schedules agree on final provider state. They preserve every indexed callback result of the successful serial run. Extra positions can be occupied only when the serial run ended on a failing job"]
      assumptions := serial.assumptions ++ [
        "The hosted contract concerns only reached requests. Each suspension preserves the projection of shared cells, counts and cancellation tokens"] }
    let info := nativeTask p "group" info
    if let some c := Repeated.link? ⟨l,plan⟩ then return repeated c.task info
    if let some c := Preserving.link? ⟨l,plan⟩ then return preserving c.task info
    return info
  return serial

private def body (row : CheckedProc × Result Details) : Value :=
  let (q,r) := row
  let fields := [("procedure",encode q.decl.name),("sourceName",encode q.decl.sourceName),("location",encode q.decl.location)]
  match r with
  | .ok info => object (fields ++ [("status",encode "conditional"),("targets",encode info.targets)])
  | .error reason => object (fields ++ [("status",encode "unsupported"),("reason",encode reason)])

def libraryProtocolReports (p : Checked) : List (String × Value) :=
  let src := p.declarations
  let bindings := p.procs.map (binding src p)
  have order : bindings.map Binding.proc = p.procs := by
    simp [bindings, Function.comp_def, binding]
  let rows := bindings.filterMap fun b =>
    let q := b.proc
    let member := Identifier.short q.decl.sourceName
    if q.decl.sourceName == "task_group" then some (q,taskGroup p b.group.get)
    else if q.decl.sourceName == "task_pair" then some (q,taskPair b.pair.get)
    else if let some s := C.Sync.Joined.certify? p q then some (q,.ok (handshake s))
    else if let some op := C.Sync.Atomic.all.find? (C.Sync.Atomic.Public.name · == member) then
      let outcome := if (C.Sync.Atomic.Public.select op p q).isSome then .ok (atomic op)
        else .error "the atomic wrapper needs the declared raw symbol and matching public and provider slots on both exits"
      some (q,outcome)
    else if let some info := client? bindings order q then some (q,.ok info)
    else if let some outcome := Reference.Library.SharedCell.Creation.assess p q then some (q,outcome.map fun _ => created)
    else if let some outcome := Reference.Library.SharedCell.assess p q then some (q,outcome.map transfers)
    else (Reference.Library.Protocols.assess p q).map fun outcome => (q,outcome.map (details p))
  if rows.isEmpty then [] else
  let certs := rows.filterMap (·.2.toOption)
  let all (field : Details → List String) := (certs.flatMap field).eraseDups
  let summary := match rows.find? (fun row => !row.2.isOk) with
    | some (q,.error reason) => unsupported p q.decl.name none reason
    | _ => conditional (all (·.theorems)) (all (·.claims))
        (["Complete provider-backed Reference executions of the listed bodies with their declared inputs"] ++ all (·.assumptions))
  let counts := [("applicable",encode rows.length),("certified",encode certs.length)]
  [("libraryProtocols",withField (counted summary counts) "instances" (.array (rows.map body)))]

end Vive.Compiler.Coverage
