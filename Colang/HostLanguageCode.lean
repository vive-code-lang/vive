import Colang.Host
import Colang.Language

/-! Compile the checked Linux host's actual command list to ordinary Language
    procedures. Procedure zero is a common unwinder. The entry procedure is one.
    Control-flow edges, success/failure returns, and the three worker loops remain
    in the erased core. Command replies supply environmental nondeterminism. -/
namespace Colang.HostLanguage
open Host (Action Command Resource Choice Disposition)
open Language (Effect Instr Machine Turn)

inductive Ty where
  | ready (live : List Resource)
  | spawn (live : List Resource) | work (live : List Resource)
  | join (live : List Resource) | drained (live : List Resource)
  | interrupted (expected : List Resource) | paused (live : List Resource)
  | closing | final
  deriving DecidableEq, Repr

inductive Op where
  | ordinary (cmd : Command)
  | isWaiting | resume | groupBegin | spawn | work | join | groupEnd | releaseHead | verdict
  deriving Repr

abbrev Cut := Empty

abbrev after := Host.liveAfter

def primRule : Op → Ty → Option (Option Ty × Option Ty)
  | .ordinary cmd, .ready live =>
    if cmd != .workers && Host.checkFrom live [cmd]
    then some (some (.ready (after live cmd)), some (.interrupted (after live cmd))) else none
  | .isWaiting, .interrupted live => some (some (.paused live), some .closing)
  | .resume, .paused live => some (some (.ready live), some (.interrupted live))
  | .groupBegin, .ready live =>
    if Host.usable Host.borrowed live then some (some (.spawn live), some .closing) else none
  | .spawn, .spawn live => some (some (.spawn live), some (.work live))
  | .work, .work live => some (some (.work live), some (.join live))
  | .join, .join live => some (some (.join live), some (.drained live))
  | .groupEnd, .drained live => some (some (.ready live), some .closing)
  | .releaseHead, .closing => some (some .closing, some .final)
  | .verdict, .final => some (some .final, some .final)
  | _, _ => none

def fits (a b : Ty) : Bool :=
  match a, b with
  | .ready _, .closing => true
  | _, _ => decide (a = b)

def rules : Language.Rules Ty Op Cut where
  prim := primRule
  split := Empty.elim
  join := Empty.elim
  fits := fits

structure IOState where
  limit : Nat
  total : Nat
  cursor : Nat
  attempts : List Host.Attempt
  priorLog : List Action

structure Data where
  machine : Host.Machine := {}
  reason : Disposition := .next
  worker : HostWorker.State := HostWorker.initial 0
  log : List Action := []
  pendingIO : Option IOState := none

structure Event where
  command : Option Choice := none
  worker : HostWorker.Turn := .wait
  replies : List Host.Reply := []

def event (w : HostWorker.Turn) : Turn Event := ⟨[], true, ⟨none,w,[]⟩⟩
def admin : Turn Event := event .wait
def reply (c : Choice) : Turn Event := ⟨[],true,⟨some c,.wait,[]⟩⟩

def ioTurn (rs : List Host.Reply) : Turn Event := ⟨[],true,⟨none,.wait,rs⟩⟩

def suspended (cmd : Command) (x : Data) (c : Choice) : IOState :=
  let uses := match cmd with
    | .call op => op.uses.map Action.use
    | _ => []
  let tr := Host.transferFrom c.requestLimit c.transferSize 0 c.replies
  ⟨c.requestLimit, c.transferSize, tr.cursor, tr.attempts, x.log ++ uses⟩

def resumeIO (x : Data) (rs : List Host.Reply) : Option (Effect Data Unit) := do
  if rs.isEmpty then return .wait
  let io ← x.pendingIO
  let tr := Host.transferFrom io.limit io.total io.cursor rs
  let _ ← Host.replayIo io.total io.cursor tr.attempts
  let next := { io with cursor := tr.cursor, attempts := io.attempts ++ tr.attempts }
  let y := { x with
    reason := tr.outcome
    log := io.priorLog ++ [.io io.total next.attempts]
    pendingIO := if tr.outcome = .waiting then some next else none }
  return .next (decide (tr.outcome = .next)) y ()

def emit (x : Data) (as : List Action) : Option Data := do
  let m ← Host.exec x.machine as
  return {x with machine := m, log := x.log ++ as}

/-- Each active worker step observes at most one syscall/foreground completion.
    A join without a positive receipt retains its child. The independent host
    machine sees each emitted event before control leaves this instruction. -/
def stepWorker (mode : HostWorker.Mode) (x : Data) (w : HostWorker.Turn) : Option (Effect Data Unit) := do
  if x.worker.mode != mode then return .next false x ()
  let (next, observed) := HostWorker.step x.worker w
  let y ← emit x (observed.toList.map Action.worker)
  return .next (decide (next.mode = mode)) { y with worker := next } ()

def effect (closed : Resource → Bool) : Op → Data → Unit → Event → Option (Effect Data Unit)
  | .ordinary cmd, x, _, e => do
    let some c := e.command | return .wait
    let f := Host.expand cmd x.machine.live c
    let y ← emit x f.actions
    let io := if f.outcome = .waiting then some (suspended cmd x c) else none
    return .next (decide (f.outcome = .next)) { y with reason := f.outcome, pendingIO := io } ()
  | .isWaiting, x, _, _ => some (.next (decide (x.reason = .waiting)) x ())
  | .resume, x, _, e => resumeIO x e.replies
  | .groupBegin, x, _, e => do
    let some c := e.command | return .wait
    if c.before then return .next false {x with reason := .cancelled} ()
    if !c.clockStarted then return .next false {x with reason := .failed} ()
    return .next true {x with worker := HostWorker.initial c.group.children} ()
  | .spawn, x, _, e => stepWorker .spawning x e.worker
  | .work, x, _, e => stepWorker .working x e.worker
  | .join, x, _, e => stepWorker .joining x e.worker
  | .groupEnd, x, _, e => do
    if x.worker.mode != .done || !x.machine.pending.isEmpty then none else
      let exit := (e.command.map Host.Choice.result).getD .success
      let outcome := Host.disposition (x.worker.outcome.retain exit)
      return .next (decide (outcome = .next)) { x with reason := outcome } ()
  | .releaseHead, x, _, _ => do
    if x.reason = .waiting then return .wait
    match x.machine.live with
    | [] => return .next false x ()
    | r :: _ =>
      let y ← emit x [.release r]
      let reason := if x.reason = .next && !closed r then .failed else x.reason
      return .next true { y with reason } ()
  | .verdict, x, _, _ => some (.next (decide (x.reason = .next)) x ())

def runtime (closed : Resource → Bool) : Language.Runtime Data Op Cut Event Unit where
  prim := effect closed
  split := Empty.elim
  join := Empty.elim

abbrev Proc := Language.Proc Ty Op Cut
abbrev Image := Language.Image Op Cut
abbrev State := Machine Data Cut

theorem chain (rt : Language.Runtime Data Op Cut Event Unit) (image : Image) (q : State)
    (xs ys : List (Turn Event)) :
    Language.run rt image q () (xs ++ ys) =
      (Language.run rt image q () xs).bind (fun (s,g) => Language.run rt image s g ys) := by
  induction xs generalizing q with
  | nil => rfl
  | cons e es ih =>
    cases h : Language.step rt image e q () with
    | none => simp [Language.run, h]
    | some pair => obtain ⟨s, ⟨⟩⟩ := pair; simp [Language.run, h, ih]

def Walk (closed : Resource → Bool) (image : Image) (a b : State) : Prop :=
  ∃ turns, Language.run (runtime closed) image a () turns = some (b, ())

theorem Walk.refl (q : State) : Walk closed image q q := ⟨[], rfl⟩

theorem Walk.single (e : Turn Event) (step : Language.step (runtime closed) image e a () = some (b, ())) :
    Walk closed image a b := ⟨[e], by simp [Language.run, step]⟩

theorem Walk.trans (p : Walk closed image a b) (q : Walk closed image b c) : Walk closed image a c := by
  obtain ⟨xs, hx⟩ := p
  obtain ⟨ys, hy⟩ := q
  exact ⟨xs ++ ys, by simp [chain, hx, hy]⟩

private def workerStage (live : List Resource) : HostWorker.Stage → Ty × Instr Op Cut
  | .startChildren => (.spawn live, .prim .spawn 1 2)
  | .foreground => (.work live, .prim .work 2 3)
  | .joinStarted => (.join live, .prim .join 3 4)

/-- The C renderer and the core compiler consume the same stage order. In the
    core each stage is a loop, with its own admission or receipt transition. -/
def workerProc (live : List Resource) (next : Nat) : Proc where
  entry := .ready live
  exits := (.final, .final)
  blocks := [(.ready live, .prim .groupBegin 1 6)] ++ HostWorker.control.map (workerStage live) ++
    [(.drained live, .prim .groupEnd 5 6), (.ready live, .tail next), (.closing, .tail 0)]

def cmdProc (live : List Resource) (cmd : Command) (next : Nat) : Proc :=
  if cmd = .workers then workerProc live next else
    ⟨.ready live, (.final, .final), [(.ready live, .prim (.ordinary cmd) 1 2),
      (.ready (after live cmd), .tail next), (.interrupted (after live cmd), .prim .isWaiting 3 4),
      (.paused (after live cmd), .prim .resume 1 2), (.closing, .tail 0)]⟩

def cleanupProc : Proc :=
  ⟨.closing, (.final, .final), [(.closing, .prim .releaseHead 0 1), (.final, .prim .verdict 2 3),
    (.final, .ret true), (.final, .ret false)]⟩

def endProc (live : List Resource) : Proc :=
  ⟨.ready live, (.final, .final), [(.ready live, .tail 0)]⟩

def procedures (i : Nat) (live : List Resource) : Host.Program → List Proc
  | [] => [endProc live]
  | c :: tail => cmdProc live c (i+1) :: procedures (i+1) (after live c) tail

def compile (p : Host.Program) : Language.Program Ty Op Cut := cleanupProc :: procedures 1 [] p

def code (p : Proc) := p.blocks.map Prod.snd

private abbrev CheckedIn (p : List Proc) (f : Proc) :=
  Language.edge rules f f.entry 0 && f.blocks.all (fun (t,i) => Language.checkBlock rules p f t i)

private theorem cleanup_checked (p : List Proc) : CheckedIn p cleanupProc = true := rfl

private theorem end_checked (p : List Proc) (live) (root : p[0]? = some cleanupProc) :
    CheckedIn p (endProc live) = true := by
  simp [CheckedIn, endProc, cleanupProc, Language.edge, Language.checkBlock, Language.both,
    Language.pick, rules, fits, root]

private theorem command_checked (p : List Proc) (c : Command) (live : List Resource) (next : Nat)
    (ok : Host.checkFrom live [c] = true) (root : p[0]? = some cleanupProc)
    (succ : p[next]? = some callee) (entry : callee.entry = .ready (after live c))
    (exits : callee.exits = (.final,.final)) : CheckedIn p (cmdProc live c next) = true := by
  cases c <;> simp_all [CheckedIn, after, Host.liveAfter, cmdProc, workerProc, workerStage, HostWorker.control,
    cleanupProc, Language.edge, Language.checkBlock, Language.both, Language.pick, Host.checkFrom,
    rules, primRule, fits]

private theorem procedure_entry (i live tail) :
    ∃ f, (procedures i live tail)[0]? = some f ∧ f.entry = .ready live ∧ f.exits = (.final,.final) := by
  cases tail with
  | nil => exact ⟨_, rfl, rfl, rfl⟩
  | cons c cs =>
    refine ⟨_, rfl, ?_, ?_⟩ <;> cases c <;> rfl

private theorem generated_checked (pfx : List Proc) (hroot : pfx[0]? = some cleanupProc)
    (live : List Resource) (tail : Host.Program) (ok : Host.checkFrom live tail = true) :
    let generated := procedures pfx.length live tail
    generated.all (CheckedIn (pfx ++ generated)) = true := by
  induction tail generalizing pfx live with
  | nil =>
    change CheckedIn (pfx ++ [endProc live]) (endProc live) && true = true
    have nonempty : 0 < pfx.length := by
      cases pfx with
      | nil => cases hroot
      | cons => simp
    simpa using end_checked (pfx ++ [endProc live]) live ((List.getElem?_append_left nonempty).trans hroot)
  | cons c cs ih =>
    have nonempty : 0 < pfx.length := by
      cases pfx with
      | nil => cases hroot
      | cons => simp
    let head := cmdProc live c (pfx.length+1)
    let prefix' := pfx ++ [head]
    let rest := procedures (pfx.length+1) (after live c) cs
    let image := prefix' ++ rest
    have r0 : prefix'[0]? = some cleanupProc := (List.getElem?_append_left nonempty).trans hroot
    have ri : image[0]? = some cleanupProc := (List.getElem?_append_left (by simp [prefix'])).trans r0
    have splitCheck : Host.checkFrom live [c] = true ∧ Host.checkFrom (after live c) cs = true := by
      cases c <;> simpa [Host.checkFrom, after, Host.liveAfter] using ok
    obtain ⟨callee, he, entry, exits⟩ := procedure_entry (pfx.length+1) (after live c) cs
    have succ : image[pfx.length+1]? = some callee := by
      rw [show pfx.length+1 = prefix'.length by simp [prefix'], List.getElem?_append_right (Nat.le_refl _)]
      simpa [rest] using he
    have hc := command_checked image c live (pfx.length+1) splitCheck.1 ri succ entry exits
    have restOK := ih prefix' r0 (after live c) splitCheck.2
    simpa [procedures, head, rest, image, prefix', List.append_assoc] using
      (Bool.and_eq_true_iff.mpr ⟨hc, by simpa [image, prefix', rest] using restOK⟩ :
        CheckedIn image head && rest.all (CheckedIn image) = true)

/-- Host programs accepted by name/ownership checking compile to a fully
    checked common Language program, including both branches of worker startup. -/
theorem compile_checked (program : Host.Program) (ok : Host.check program = true) :
    Language.check rules (compile program) = true := by
  have declarations := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have bodies := generated_checked [cleanupProc] rfl [] program declarations
  change (CheckedIn (compile program) cleanupProc &&
    (procedures 1 [] program).all (CheckedIn (compile program))) = true
  exact Bool.and_eq_true_iff.mpr ⟨cleanup_checked (compile program), bodies⟩

theorem batch_checked : Language.check rules (compile Host.batch) = true :=
  compile_checked Host.batch Host.batch_checked

end Colang.HostLanguage
