-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Trace
import Vive.C.Views.Worker.Delivery
import Vive.C.Views.Worker.Writes
import ViveProofs.Optimization.BitDemand.Machine
import ViveProofs.Renderer.Views.Counted.Machine
import ViveProofs.Renderer.Views.Motion.Transitions
import ViveProofs.Renderer.Views.Motion.Entry
import ViveProofs.Renderer.Views.Ordinal.Tracking
import ViveProofs.Renderer.Views.Group.Reach
import ViveProofs.Renderer.Views.Group.Dispatch
import ViveProofs.Renderer.Views.Group.Labels
import ViveProofs.Renderer.Views.Group.Preflight
import ViveProofs.Renderer.Views.Group.Entering
import ViveProofs.Renderer.Views.Group.Leaving
import ViveProofs.Renderer.Views.Group.Scalars
import ViveProofs.Renderer.Views.Projection.Return

/-! Each suspension retains the pure caller slots and their C
    objects. Their backing remains live across worker edits.
    The active and suspended invocations share one current heap
    and a single upper bound on writable coordinates. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Call (Site)
open Interleaving (Addresses Confined)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {root sym : String} {policy : RunPolicy}
section
variable {notes : Core.Typing.Notes} {f g : Member p unit.definitions}
variable {site : Site} {xs : List Nat} {ws : List CallWindow} {y n pc : Nat}

abbrev Invocation (_b : Bridge f g site xs ws y n) (pc : Nat) :=
  f.proc.code[pc]? = some (.step (.call g.key.1 [] xs ws) y n)

def parked (_b : Bridge f g site xs ws y n) (pc : Nat) (s : Slots) (parents : List (Nat × ByteView)) : Machine.Continuation :=
  Machine.Frame.save ⟨f.proc,pc,s⟩ xs parents y n

def saved (b : Bridge f g site xs ws y n) (c : C.Views.Slots) : C.Views.Program.Saved :=
  ⟨f.worker,c,b.routes,site⟩

def input (b : Bridge f g site xs ws y n) (s : Slots) := entrySlots g.proc (Transfers.enter s b.plan)

end

def Received (p : Checked) (q : CheckedProc) (start : Slots) :=
  ∃ args, FrameOccupancy.Composition.Inputs p.records q.decl args ∧ start = entrySlots q args

@[simp] abbrev representedBy {cfg : Fields p root} {f : Member p texts} (mode : Option (ViewC.Projection.Body cfg f)) (s : Slots) :=
  match mode with
  | none => s
  | some _ => Projection.represented f.worker.vars s

def display {cfg : Fields p root} {f : Member p texts} (mode : Option (ViewC.Projection.Body cfg f)) (e : Effect) :=
  {e with slots := representedBy mode e.slots}

structure Current (im : Image p root sym unit cfg extraRule) (notes : Core.Typing.Notes) (policy : RunPolicy) (scope : Addresses)
    (m : Memory) (f : Member p unit.definitions) (start : Slots) (pc : Nat) (s : Slots) (c : C.Views.Slots) (loc : String := C.label pc) (mode : Option (ViewC.Projection.Body cfg f) := none) : Prop where
  member : f ∈ im.all
  gates : Allowed f.gates start
  received : Received p f.proc start
  live : C.Views.Control.Attached f.worker loc pc
  trace : Trace p root notes policy f.proc start pc s
  pins : Loans.Pinned f.worker loc c
  normalized : C.Views.Normalized f.worker.vars c
  storage : FrameStore f.worker m (representedBy mode s) c
  permits : Within (footprint f.worker.vars c) scope
  ordinals : Renderer.Views.Ordinal.Tracking f.proc f.worker policy loc pc s c
  memos : Motion.Recorded f.motion.plan f.worker loc c

section
variable {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}

theorem Current.typed (cur : Current im notes policy scope m f start pc s c loc mode) :
    Typed.Active p root notes policy f.proc start pc s := cur.trace.typed

theorem Current.history (cur : Current im notes policy scope m f start pc s c loc mode) :
    StagedPath p policy f.proc start pc s := cur.trace.history

theorem Current.descriptors (cur : Current im notes policy scope m f start pc s c loc mode) : Descriptors f.worker.vars (representedBy mode s) := by
  intro place i xs ref got
  apply Views.descriptors f.layout.2.1 f.layout.2.2.1 cur.typed (xs := xs) ref
  cases mode with
  | none => exact got
  | some _ =>
    simp only [representedBy,Projection.represented,WordDemand.project,Array.getElem?_mapIdx] at got
    cases hit : s[i]? with
    | none => simp [hit] at got
    | some item =>
      cases item with
      | none => simp [hit,WordDemand.projectCell] at got
      | some v => cases v <;> simp [hit,WordDemand.projectCell] at got <;> simp_all

theorem Current.frameWidth (cur : Current im notes policy scope m f start pc s c loc mode) :
    f.proc.decl.slots.length ≤ s.size := by
  obtain ⟨args,ins,eq⟩ := cur.received
  simp [cur.history.frame_size,eq,entrySlots,Proc.slots,ins.arity]

theorem Current.keep (cur : Current im notes policy scope m f start pc s c loc mode)
    (fetch : f.worker.fetch loc = some b) (edge : dst ∈ b.targets) (pass : C.Views.Motion.passive b)
    (same : Motion.Stable f.worker.vars b c t) : Motion.Recorded f.motion.plan f.worker dst t :=
  cur.memos.keep f.motion.accepted fetch edge pass same

theorem Current.retain (cur : Current im notes policy scope m f start pc s c loc mode)
    (fetch : f.worker.fetch loc = some b) (edge : dst ∈ b.targets) (pass : C.Views.Motion.passive b) :
    Motion.Recorded f.motion.plan f.worker dst c :=
  cur.keep fetch edge pass (Motion.stay _ _ _)

theorem Current.resume (cur : Current im notes policy scope m f start pc s c loc mode)
    (fetch : f.worker.fetch loc = some (.call call_)) (edge : dst ∈ (C.Views.Block.call call_).targets)
    (placed : call_.routes f.worker.vars params = some rs) : Motion.Recorded f.motion.plan f.worker dst (C.Views.Call.restore c out rs) :=
  cur.memos.restore f.motion.accepted fetch edge placed

theorem Current.written (cur : Current im notes policy scope m f start pc s c loc mode)
    (fetch : f.worker.fetch loc = some b) (ran : b.eval f.worker.vars c heap = some (.running out)) :
    Motion.Recorded f.motion.plan f.worker out.label out.slots :=
  cur.memos.primitive f.motion.accepted fetch ran

theorem Current.advanceOrdinal (cur : Current im notes policy scope m f start pc s c loc mode)
    (fetch : f.worker.fetch loc = some b) (edge : dst ∈ b.targets) (simple : Renderer.Views.Ordinal.isolated b)
    (step : RawStep f.proc policy pc s k t) : Renderer.Views.Ordinal.Tracking f.proc f.worker policy dst k t result_ :=
  cur.ordinals.more cur.live fetch edge (Bool.and_eq_true_iff.mp simple).1 (by
    intro active
    simp [Renderer.Views.Ordinal.isolated,active] at simple) step

theorem Current.calledOrdinal (cur : Current im notes policy scope m f start pc s c loc mode)
    {site : C.Views.Call.Site} (fetch : f.worker.fetch loc = some (.call site))
    (edge : dst ∈ (C.Views.Block.call site).targets) (placed : site.routes f.worker.vars params = some rs)
    (step : RawStep f.proc policy pc s k t) :
    Renderer.Views.Ordinal.Tracking f.proc f.worker policy dst k t (C.Views.Call.restore c values_ rs) :=
  cur.ordinals.more cur.live fetch edge rfl (fun _ => Renderer.Views.Iteration.Keeps.restore placed) step

theorem Current.stepOrdinal (cur : Current im notes policy scope m f start pc s c loc mode)
    (fetch : f.worker.fetch loc = some b) (run_ : b.eval f.worker.vars c heap = some (.running frame))
    (step : RawStep f.proc policy pc s k t) : Renderer.Views.Ordinal.Tracking f.proc f.worker policy frame.label k t frame.slots :=
  cur.ordinals.more cur.live fetch (C.Views.Block.successor run_).1 (Renderer.Views.Ordinal.primitive run_)
    (fun _ => Renderer.Views.Iteration.kept (C.Views.Block.successor run_).2) step

theorem Current.exitStore (cur : Current im notes policy scope m f start pc s c loc mode) :
    Projection.ExitStore f.worker m s c := by
  cases mode with
  | none => exact Projection.projectStore cur.storage cur.normalized
  | some _ => exact cur.storage

theorem Current.published (cur : Current im notes policy scope m f start pc s c loc mode) :
    Projection.Published f.worker m s c := by
  refine ⟨cur.storage.size,?_⟩
  cases mode with
  | none => exact Projection.fromResident cur.storage (by simp [C.Scalar.Worker.vars])
  | some body => exact Projection.shared body.wide cur.storage

theorem Current.project (cur : Current im notes policy scope m f start pc s c loc) (body : ViewC.Projection.Body cfg f) :
    Current im notes policy scope m f start pc s c loc (some body) :=
  {cur with storage := cur.exitStore}

end

inductive Stack (im : Image p root sym unit cfg extraRule) (notes : Core.Typing.Notes) (policy : RunPolicy) (scope : Addresses) (m : Memory) :
    Member p unit.definitions → Slots → List Machine.Continuation → List C.Views.Program.Saved → Prop where
  | root (form : Interface im.top f) (ranges : Transfers.Separation.Accounts im.separation.claims f.proc start) : Stack im notes policy scope m f start [] []
  | push {f g : Member p unit.definitions} {site : Site} (b : Bridge f g site xs ws y n) (where_ : Invocation b pc)
      (fetch : f.worker.fetch loc = some (.call site))
      (before : Current im notes policy scope m f start pc s c loc)
      (opened : prepareCall s xs ws = .ok (some (Transfers.enter s b.plan,parents)))
      (older : Stack im notes policy scope m f start ks ls) (form : Interface g current) :
      Stack im notes policy scope m current (input b s) (parked b pc s parents :: ks) (saved b c :: ls)

inductive Related (im : Image p root sym unit cfg extraRule) (notes : Core.Typing.Notes) (policy : RunPolicy) (scope : Addresses)
    (initial : Memory) : Machine.Next → C.Views.Program.Next → Prop where
  | next (cur : Current im notes policy scope m f start pc s c loc mode)
      (stack : Stack im notes policy scope m f start ks ls) (effects : Confined scope initial m) :
      Related im notes policy scope initial (.next ⟨f.proc,pc,s⟩ ks m) (.go f.worker ⟨loc,c,m.regions⟩ ls)
  | inside (cur : Current im notes policy scope m f start pc s c loc mode)
      (stack : Stack im notes policy scope m f start ks ls) (effects : Confined scope initial m)
      (track : CountedLoop.Tracked cursor f.worker ⟨loc,c,m.regions⟩) :
      Related im notes policy scope initial (.next ⟨f.proc,pc,s⟩ ks m) (.inside f.worker ⟨loc,c,m.regions⟩ cursor ls)
  | comparing (cur : Current im notes policy scope m f start pc s c loc mode)
      (stack : Stack im notes policy scope m f start ks ls) (effects : Confined scope initial m)
      (track : Scan.Tracked f.worker cursor physical ⟨loc,c,m.regions⟩) :
      Related im notes policy scope initial (.next ⟨f.proc,pc,s⟩ ks m) (.comparing f.worker physical cursor ls)
  | delayed (cur : Current im notes policy scope m f start pc s c loc mode)
      (stack : Stack im notes policy scope m f start ks ls) (effects : Confined scope initial m)
      (remaining : C.Views.Program.Passage (C.Views.Program.resolve unit.definitions) C.Views.Packed.portable (k+1)
        (.go f.worker ⟨loc,c,m.regions⟩ ls) expected)
      (finish : C.Views.Program.Delivery im.definition.worker.params.length expected physical) :
      Related im notes policy scope initial (.next ⟨f.proc,pc,s⟩ ks m) (.delayed frame physical k)
  | writing (more : ViveProofs.Optimization.BitDemand.advance cfg.read p policy a ks m = .ok next)
      (final : Related im notes policy scope initial next (C.Views.Program.last w f place lo dst ls)) :
      Related im notes policy scope initial (.next a ks m) (.writing w f place lo dst ls)
  | done (typed : Typed.Parameters p.records im.proc.decl (im.proc.decl.liveOnExit ok) s)
      (st : Projection.Published im.definition.worker m s c) (edits : Confined scope initial m) :
      Related im notes policy scope initial (.stop (.returned ok s) m) (.stop ok c m.regions)

variable {cfg : Fields p root} {im : Image p root sym unit cfg extraRule} {m next : Memory} {scope : Addresses}

theorem Related.follow (h : Related im notes policy scope m src base) (link : CountedLoop.Follows base actual) :
    Related im notes policy scope m src actual := by
  cases link with
  | same => exact h
  | comparing track => cases h with | next cur stack edit => exact .comparing cur stack edit track
  | active track => cases h with | next cur stack edit => exact .inside cur stack edit track

open C.Views.Program (Passage Resolver Delivery PrefixEq pause delay leave)

theorem Stack.delivers {f : Member p unit.definitions} (stack : Stack im notes policy scope m f start ks ls)
    (equal : PrefixEq f.worker.params.length logical actual) :
    Delivery im.definition.worker.params.length (leave ok logical heap ls) (leave ok actual heap ls) := by
  cases stack with
  | root form _ => exact .returned (by rw [form.params] at equal; exact equal)
  | push b _ _ _ _ _ form =>
    rw [form.params] at equal
    simp only [leave,saved]
    rw [equal.restore (b.binds.1.symm.trans (size b))]
    exact .same

theorem Related.deliver (h : Related im notes policy scope m src base)
    (finish : Delivery im.definition.worker.params.length base actual) : Related im notes policy scope m src actual := by
  cases finish with
  | same => exact h
  | returned eq => cases h with | done types st edit => exact .done types (st.replace eq.size eq.cells) edit

theorem Related.hold (h : Related im notes policy scope m src base)
    (trail : Passage (C.Views.Program.resolve unit.definitions) C.Views.Packed.portable k base final)
    (finish : Delivery im.definition.worker.params.length final physical) :
    Related im notes policy scope m src (pause frame physical k) := by
  cases trail with
  | done => exact h.deliver finish
  | step quiet rest => cases h with | next cur stack effects => exact .delayed cur stack effects (.step quiet rest) finish

inductive Adjustment (find : Resolver) (arity : Nat) : C.Views.Program.Next → C.Views.Program.Next → Prop where
  | standard (link : CountedLoop.Follows base actual) : Adjustment find arity base actual
  | deliver (pass : Passage find C.Views.Packed.portable k base final) (pub : Delivery arity final physical) :
      Adjustment find arity base (pause frame physical k)

theorem Adjustment.fused (pass : Passage find C.Views.Packed.portable k base (.go w frame ls)) :
    Adjustment find arity base (delay w frame ls k) := .deliver pass .same

theorem Related.adjust (h : Related im notes policy scope m src base)
    (track : Adjustment (C.Views.Program.resolve unit.definitions) im.definition.worker.params.length base actual) :
    Related im notes policy scope m src actual := by
  cases track with
  | standard link => exact h.follow link
  | deliver pass done => exact h.hold pass done

theorem Current.after (cur : Current im notes policy scope m f start pc s c loc) (edit : Confined scope m next) :
    Current im notes policy scope next f start pc s c loc :=
  ⟨cur.member,cur.gates,cur.received,cur.live,cur.trace,cur.pins,cur.normalized,cur.storage.after edit,cur.permits,cur.ordinals,cur.memos⟩

theorem Stack.after (stack : Stack im notes policy scope m f start ks ls) (edit : Confined scope m next) :
    Stack im notes policy scope next f start ks ls := by
  induction stack with
  | root form ranges => exact .root form ranges
  | push b site fetch before prep _ form ih => exact .push b site fetch (before.after edit) prep ih form

theorem frameEntry {q : CheckedProc} {w : C.Views.Worker} (shape : ViewC.Group.layout q w) (st : Storage w.params.length m s c) :
    FrameStore w m (entrySlots q s) (c ++ Array.replicate w.locals.length none) := by
  exact st.establish shape.2.2.2.1 (ViewC.Group.local_count shape)

theorem Current.required_bound {im : Image p root sym unit cfg rule} (cur : Current im notes policy scope m f start pc s cs loc mode)
    (words : f.wordSuffix) {i : Nat} {v} (value : (representedBy mode s)[i]? = some (some v))
    (req : Required (some ⟨f.worker.params.length,f.worker.vars⟩) i v) : i < f.worker.vars.length := by
  by_cases outer : i < f.worker.vars.length
  · exact outer
  have value : s[i]? = some (some v) := by
    cases mode with
    | none => exact value
    | some _ =>
      have wide : C.Views.word32 f.worker.vars i = false := by
        simp [C.Views.word32,List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt outer)]
      rw [←Projection.wide wide]; exact value
  have ref_ := cur.typed.physical
  have hi : i < f.proc.decl.slots.length := by
    simpa [ref_.size,ref_.width,Core.Typing.env] using (Array.getElem?_eq_some_iff.mp value).1
  have kind : (Core.Typing.env p f.proc.decl notes.plan).ty i = .word := by
    simp [Core.Typing.Env.ty,Core.Typing.Env.slot,Core.Typing.env,hi]
    refine words _ (List.mem_of_getElem? (i:=i-f.worker.vars.length) ?_)
    simp [Nat.add_sub_of_le (Nat.le_of_not_gt outer),hi]
  have shape := (ref_.slot i).typed v (by simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,value])
  rw [kind] at shape
  cases shape
  rcases req _ rfl with param | name
  · exact Nat.lt_of_lt_of_le param (by simp [C.Scalar.Worker.vars])
  · simp [C.Views.namedAt,List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt outer)] at name

end ViveProofs.Renderer.Views.Group
