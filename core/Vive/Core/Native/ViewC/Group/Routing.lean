-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Analysis.Zipped
import Vive.C.Views.Worker.Dispatch
import Vive.C.Views.Worker.Control
import Vive.C.Views.Worker.Loans
import Vive.C.Views.Worker.Regions
import Vive.Core.Native.ViewC.Hoisted.Region
import Vive.Core.Native.ViewC.Worker
import Vive.Core.Native.Transfers.Retention
import Vive.Core.Typing.Rules
import Vive.Core.Native.ViewC.Motion.Frame

/-! A call connects the source procedure selected by its declared
    name to the C worker selected by the actual call symbol. The
    existing transfer layout supplies every whole operand, temporary,
    window and guard. Compare these to the routes read from C. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views (Vars Variable Worker)
open C.Views.Call (Site Route)
open C.Views.Program (Index)
abbrev Key := String × String

abbrev Gates := C.Views.Claims

abbrev localLayout (q : CheckedProc) (w : Worker) :=
  types q.decl.args w.params ∧ types (q.decl.locals.take w.locals.length) w.locals ∧
    Reference.VacantLocals q q.decl.locals.length ∧ q.decl.nativeLeaf.isNone

abbrev layout (q : CheckedProc) (w : Worker) := C.Views.Control.name w.entry = C.label 0 ∧ localLayout q w

theorem local_count (h : layout q w) : w.locals.length ≤ q.decl.locals.length := by
  have h := congrArg List.length h.2.2.1
  simp only [List.length_map,List.length_take] at h
  omega

@[inline] private def carrierWidth (formal : Bool) (slot : Slot) (v : Variable) :=
  match slot.ty with
  | .fp .binary32 => v.word32
  | .fp .binary64 => !v.word32
  | _ => !formal || !v.word32

abbrev Widths (proc : CheckedProc) (w : Worker) :=
  Analysis.Zipped.all proc.decl.args w.params (carrierWidth true) ∧
  Analysis.Zipped.all proc.decl.locals w.locals (carrierWidth false)

structure Member (p : Checked) (texts : List String) where
  key : Key
  gates : Gates
  proc : CheckedProc
  callViews : Thunk (Std.HashSet Nat)
  found : p.findProc? key.1 = some proc
  definition : C.Views.Program.Definition texts key.2
  layout : Group.layout proc definition.worker
  motion : Motion.Frame proc definition.worker
  flags : Thunk (List (Hoisted.Region proc definition.worker))
  ordinals : Thunk (List (Ordinal.Region proc definition.worker))
  areas : C.Views.Regions definition.worker
  body : Typing.body proc
  callback : proc.decl.callback.isNone
  linked : C.Views.linked definition.worker
  widths : Widths proc definition.worker
  loans : ∀ row ∈ definition.worker.blocks, C.Views.Loans.anchored definition.worker row.2
  /-- Jump validation and instruction selection share the first block at each label. -/
  lookup : (l : String) → {row : Option C.Views.Block // definition.worker.fetch l = row}

abbrev Member.worker (f : Member p texts) := f.definition.worker

/-- Only words can be absent where private loop counters start. -/
abbrev Member.wordSuffix (f : Member p texts) :=
  ∀ d ∈ f.proc.decl.slots.drop f.worker.vars.length, d.ty = .word

def Member.under (f : Member p texts) (loc : String) := f.gates ++ f.areas.needs loc

theorem Member.anchors {f : Member p texts} (found : f.worker.fetch l = some b) : C.Views.Loans.anchored f.worker b := by
  obtain ⟨as,bs,list,_⟩ := List.lookup_eq_some_iff.mp found
  exact f.loans (l,b) (by change (l,b) ∈ f.worker.blocks; rw [list]; simp)

@[inline] def definition (t : Index texts) (key : Key) : Result (C.Views.Program.Definition texts key.2) :=
  match C.Views.Program.locate t key.2 with
  | some d => .ok d
  | none => .error s!"{key.1}: cannot read C worker {key.2}"

def member (p : Checked) (t : Index texts) (key : Key) (gates : Gates := []) : Result (Member p texts) :=
  match h : p.findProc? key.1 with
  | some q => do
    let d ← definition t key
    let index := Analysis.Associations.ofList d.worker.blocks
    if good : Group.layout q d.worker ∧ Typing.body q ∧ q.decl.callback.isNone ∧ C.Views.targetsPresent d.worker index.lookup ∧
        Widths q d.worker ∧ (∀ row ∈ d.worker.blocks, C.Views.Loans.anchored d.worker row.2) then do
      let cert ← Motion.frame q d.worker
      let ⟨layout,body,callback,linked,widths,loans⟩ := good
      return ⟨key,gates,q,Native.callViews q,h,d,layout,cert,
        Thunk.mk (fun _ => Hoisted.regions q d.worker),Thunk.mk (fun _ => Ordinal.regions q d.worker),
        C.Views.Regions.inspect d.worker,body,callback,linked,widths,loans,fun l => ⟨index.lookup l,rfl⟩⟩
    else .error s!"{key.1}: unsupported byte worker layout"
  | none => .error s!"{key.1}: missing worker"

def editable (vars : Vars) (i : Nat) := (vars[i]?).map (·.mode.kind) = some (.bytes true)
instance : Decidable (editable vars i) := by unfold editable; infer_instance

abbrev descriptorLoan (vars : Vars) (dst src : Nat) (b : C.Views.Call.ByteWindow) :=
  C.Views.view? vars b.dst = some dst ∧ (vars[dst]?).map (·.mode.kind) = some (.bytes b.edit) ∧
  C.Views.view? vars b.parent = some src ∧ (editable vars dst → editable vars src)

def seriesLoan (vars : Vars) : Option (WindowSeries Arg) → Option C.Views.Call.Series → Bool
  | none,none => true
  | some s,some g => decide (reads vars s.pitch g.pitch ∧ reads vars s.rows g.rows ∧ reads vars s.index g.index)
  | _,_ => false

def windowLoan (vars : Vars) (src : WindowBorrow Nat Arg) (b : C.Views.Call.ByteWindow) :=
  descriptorLoan vars src.dst src.source b ∧ b.bounds?.any (fun cut =>
    decide (reads vars src.start cut.origin ∧ reads vars src.count cut.count ∧ seriesLoan vars src.series? cut.series?))
instance : Decidable (windowLoan vars src b) := by unfold windowLoan; infer_instance

def loan (q : CheckedProc) (vars : Vars) (y n : Nat) : Op → C.Views.Block → Prop
  | .borrow dst src ⟨false,[]⟩,.borrow p a label =>
      (q.decl.slots[src]?).map (·.ty) = some .word ∧ C.Views.loan? vars p = some dst ∧
        C.Views.word? vars a = some src ∧ label = C.label y
  | .scalar dst (.project src ⟨true,[]⟩),.assign p (.load (.outer (.deref a))) label =>
      C.Views.word? vars p = some dst ∧ C.Views.loan? vars a = some src ∧
        C.Views.scalar? vars (.deref a) = none ∧ label = C.label y
  | .object (.reborrow dst src),.window a yes _ =>
      yes = C.label y ∧ a.bounds? = none ∧ (q.decl.slots[src]?).any (·.ty.octetCarrier.isByteView) ∧ descriptorLoan vars dst src a
  | .openWindow w,.window a yes no => yes = C.label y ∧ no = C.label n ∧ windowLoan vars w a
  | .endLoans _,.jump label => label = C.label y
  | _,_ => False
instance : Decidable (loan q vars y n op b) := by unfold loan; split <;> infer_instance

def window (vars : Vars) (source : Nat) : Option (CallWindow × Bool) → Option C.Views.Call.Window → Prop
  | none,none => True
  | some (w,_),some lit => (w.stride = 1 ∧ lit.stride = 1) ∧ C.Views.view? vars lit.parent = some source ∧
      reads vars w.start lit.start ∧ reads vars w.count lit.count
  | _,_ => False
instance : Decidable (window vars i x y) := by unfold window; split <;> infer_instance

def tests (a : Argument) (b : Route) :=
  if a.window.any Prod.snd then b.window.elim [] C.Views.Call.Window.tests else []

/-- The public parts of a call destination. Its formal parameters
    belong either to an ordinary worker or to a parsed native adapter. -/
structure Endpoint (p : Checked) where
  key : Key
  proc : CheckedProc
  found : p.findProc? key.1 = some proc
  gates : Gates
  params : Vars
  locals : Vars
  arity : proc.decl.args.length = params.length

abbrev Endpoint.vars (g : Endpoint p) := g.params ++ g.locals

abbrev Member.endpoint (f : Member p texts) : Endpoint p :=
  ⟨f.key, f.proc, f.found, f.gates, f.worker.params, f.worker.locals, by
    simpa using congrArg List.length f.layout.2.1⟩

instance : CoeHead (Member p texts) (Endpoint p) := ⟨Member.endpoint⟩

variable {p : Checked} {texts : List String} (caller : Member p texts) (callee : Endpoint p)

abbrev Binding (j : Nat) (a : Argument) (r : Route) :=
  r.slot = a.slot ∧ r.writes = a.writes ∧ a.slot < caller.worker.vars.length ∧
    (a.writes = false → (callee.proc.decl.args[j]?).any (·.live)) ∧
    (editable callee.params j → editable caller.worker.vars a.slot) ∧
    (a.writes → editable caller.worker.vars a.slot → editable callee.params j) ∧
    window caller.worker.vars a.slot a.window r.window

abbrev Connects (plan : List Argument) (routes : List Route) :=
  plan.length = routes.length ∧ ∀ row ∈ (plan.zip routes).zipIdx,
    Binding caller callee row.2 row.1.1 row.1.2

private instance (plan : List Argument) (routes : List Route) : Decidable (Connects caller callee plan routes) := by
  unfold Connects Binding editable
  generalize caller.worker.vars = vars
  let parent := Analysis.Indexed.ordinals vars
  let child := Analysis.Indexed.ordinals callee.params
  let inputs := Analysis.Indexed.ordinals callee.proc.decl.args
  have width : vars.length = parent.val.size := rfl
  simp only [width,parent.property,child.property,inputs.property]
  infer_instance

private def types (q : CheckedProc) : {read // read = Transfers.sourceType q} := by
  let slots := Analysis.Indexed.ordinals q.decl.slots
  unfold Transfers.sourceType
  simp only [slots.property]
  exact ⟨_,rfl⟩

private def values (f : Endpoint p) :=
  f.params.zipIdx.filterMap fun (v,i) => if v.mode.pointer then none else some i

def required (callee : Endpoint p) (xs : List Nat) (plan : List Argument) :=
  (Transfers.demands xs plan).map (callee.key.1,·)

structure Bridge (site : Site) (xs : List Nat) (ws : List CallWindow) (y n : Nat) where
  direct : callee.gates = []
  named : callee.key.2 = site.symbol
  arity : xs.length = callee.proc.decl.args.length
  plan : List Argument
  layout : Transfers.Layout xs ws plan
  retention : Transfers.Retention p (required callee xs plan)
  routes : List Route
  placed : site.routes caller.worker.vars callee.params = some routes
  binds : Connects caller callee plan routes
  guards : site.tests = (plan.zip routes).flatMap fun (a,r) => tests a r
  yes : C.Views.Control.Attached caller.worker site.yes y
  no : C.Views.Control.Attached caller.worker site.no n
  refused : C.Views.Control.Attached caller.worker site.refusal n

private def require (test : Prop) [Decidable test] (message : String) : Result (PLift test) :=
  if ok : test then .ok ⟨ok⟩ else .error message

def bridge (site : Site) (xs : List Nat) (ws : List CallWindow) (y n : Nat) :
    Result (Bridge caller callee site xs ws y n) := do
  let ⟨direct⟩ ← require (callee.gates = []) "unproved callee entry conditions"
  let ⟨named⟩ ← require (callee.key.2 = site.symbol) "different C call target"
  let ⟨arity⟩ ← require (xs.length = callee.proc.decl.args.length) "different formal count"
  match made : arguments (types caller.proc).val caller.callViews (values callee) callee.proc.decl.args xs ws with
  | .error why => .error why
  | .ok plan =>
    match placed : site.routes caller.worker.vars callee.params with
    | none => throw "cannot resolve C arguments"
    | some routes =>
      let ⟨binds⟩ ← require (Connects caller callee plan routes) "different C arguments or passing modes"
      let ⟨guards⟩ ← require (site.tests = (plan.zip routes).flatMap fun (a,r) => tests a r) "different C window bounds"
      let ⟨flow⟩ ← require (C.Views.Control.Attached caller.worker site.yes y ∧
        C.Views.Control.Attached caller.worker site.no n ∧ C.Views.Control.Attached caller.worker site.refusal n) "different C continuations"
      match kept : Analysis.Reachable.reachableFromRoots (required callee xs plan) (Transfers.children p) with
      | .error why => .error why
      | .ok claims => return ⟨direct,named,arity,plan,(Transfers.layout made arity).1,⟨claims,kept⟩,
          routes,placed,binds,guards,flow.1,flow.2.1,flow.2.2⟩

end Vive.Core.Native.ViewC.Group
