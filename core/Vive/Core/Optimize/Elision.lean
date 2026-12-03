-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallBounds.Plan
import Vive.Core.Optimize.Access
import Vive.Core.Optimize.Elision.Flow
import Vive.Core.Optimize.FixedGroups.Preflight
import Vive.Core.Optimize.Loops.EntrySpan
import Vive.Core.Optimize.Loops.Inputs
import Vive.Core.StoredWordPlan
import Vive.Core.WindowBounds

namespace Vive.Core.Optimizer

inductive Body where
  | ordinary | guarded | full

/-- The first sufficient proof determines which worker bodies may omit the check. -/
inductive BoundsAt where
  | unknown | simplified | preflight | range | window | difference | entry | callWindow | returned | guardedRange | fullStore
  deriving BEq, Inhabited

def BoundsAt.admits : BoundsAt → Body → Bool
  | .unknown, _ | .guardedRange, .ordinary => false
  | .fullStore, .full => true
  | .fullStore, _ => false
  | _, _ => true

def BoundsAt.ordinary (b : BoundsAt) := b.admits .ordinary

def BoundsAt.producer : BoundsAt → String
  | .unknown => "checked fallback"
  | .simplified => "access simplification"
  | .preflight => "fixed-group preflight"
  | .range => "worker range"
  | .window => "window bound"
  | .difference => "difference-bounds"
  | .entry => "loop entry"
  | .callWindow => "incoming byte extent"
  | .returned => "returned index"
  | .guardedRange => "guarded worker range"
  | .fullStore => "full worker store"

namespace Elision

deriving instance DecidableEq for Access

/-- A cloned or rewritten instruction cannot borrow a check at this PC
    unless the planned and emitted addresses coincide in all four fields. -/
def sameAddress (p : CheckedProc) (pc : Nat) (op : Op) :=
  (Access.ofOp op).any fun a => decide (p.code[pc]?.bind Access.atInstr = some a)

/-- Re-evaluate the address of each access on the final worker. No access
    bits are inherited from an earlier graph or a context's original body. -/
def simple (p : CheckedProc) (inputs : InputPlan) (summary : EffectPlan) (enabled : Bool) :=
  if enabled && p.code.any (fun i => (Access.atInstr i).isSome)
  then accessBounds p (effects p inputs summary .extent) else #[]

structure Simple (p : CheckedProc) (graph : Checked) (inputs : InputPlan) where
  bodies : {b // b = CallFrame.bodies graph}
  frames : Frames
  origin : frames = Frames.prepare (CallFrame.bodies graph) inputs p
  sites : Thunk (Sites p frames)

def Simple.bits (b : Simple p graph inputs) : Array Bool :=
  let pcs := b.sites.get.pcs
  if pcs.isEmpty then #[] else p.code.mapIdx fun pc _ => pcs.contains pc

def start (p : CheckedProc) (graph : Checked) (inputs : InputPlan) (summary : EffectPlan) (enabled : Bool)
    (lookup : {b // b = CallFrame.bodies graph} := ⟨_,rfl⟩) : Simple p graph inputs :=
  let frames := Frames.prepare lookup.val inputs p
  ⟨lookup,frames,congrArg (Frames.prepare · inputs p) lookup.property,Thunk.mk fun _ =>
    let claims := (simple p inputs summary enabled).toList.zipIdx.filterMap fun (ok,pc) =>
      if ok then some pc else none
    selectSites p frames {} {} claims.toArray⟩

/-- A proposed stride supplies a multiplier only. Checking on the real
    incoming edges establishes induction even if discovery missed a path. -/
def hintsOf (facts : Array (Loops.Facts p)) : Hints :=
  facts.foldl (init := {}) fun hints f =>
    match f.trip with
    | none => hints
    | some t => hints.insert t.test (f.accesses.toList.map (·.step.natAbs)).eraseDups

/-- Recheck claims once for all workers of this export. Callers of a different
    export, including a second entry into the same helper, may have smaller views. -/
structure Incoming (graph : Checked) (inputs : InputPlan) where
  root : String
  rows : Loops.ExtentIndex
  checked : ∃ claims, rows = Loops.validateExtents graph root inputs claims

def incoming (graph : Checked) (root : String) (inputs : InputPlan) (claims : Loops.ExtentIndex) :
    Incoming graph inputs := ⟨root,Loops.validateExtents graph root inputs claims,claims,rfl⟩

structure Evidence (w : CallBounds.Worker) where
  graph : Checked
  inputs : InputPlan
  summary : EffectPlan
  basic : Simple w.proc graph inputs
  returned : Thunk (Option (ReturnBounds.Certificate w.proc summary.returned inputs))
  groups : List (FixedGroups.Preflight.Field w.proc)
  window : Option (Window.Plan w.proc)
  stored : StoredWord.Plan w.proc
  extents : Incoming graph inputs
  gaps : GapPlan.Plan w.proc := {}
  entries : Sites w.proc basic.frames := {}

def Evidence.withLoops (e : Evidence w) (gaps : GapPlan.Plan w.proc) (facts : Array (Loops.Facts w.proc))
    (claims : Std.HashSet Nat) : Evidence w :=
  {e with gaps, entries := if claims.isEmpty then {} else
    selectSites w.proc e.basic.frames {} (hintsOf facts) claims.toArray}

/-- A producer names a kind of evidence, never a new address. The current
    instruction supplies the storage, index and entire logical field width. -/
def Evidence.supports (e : Evidence w) (pc : Nat) (a : Access) : BoundsAt → Bool
  | .unknown => false
  | .simplified => e.basic.sites.get.pcs.contains pc
  | .returned => e.returned.get.any (·.admits pc a)
  | .preflight => decide (a.kind = .bytes) && (match a.index with
      | .reg i => e.groups.any (·.admits pc a.owner i a.width)
      | .lit _ => false)
  | .range => a.kind.hasHeader && a.width == 1 && w.ranges.admits false pc a.owner a.index
  | .guardedRange => a.kind.hasHeader && a.width == 1 && w.ranges.admits true pc a.owner a.index
  | .window => decide (a.kind = .words) && a.width == 1 && e.window.any (·.admits pc a.owner a.index)
  | .fullStore => decide (a.kind = .words) && a.width == 1 && (w.proc.code[pc]? matches some (.step (.store ..) ..)) &&
      w.stores.any (·.admits pc a.owner a.index)
  | .difference => a.kind != .host && e.gaps.proves (.indexed pc a.owner a.index a.width)
  | .entry => e.entries.pcs.contains pc
  | .callWindow => a.kind == .bytes && ((e.extents.rows.getD w.proc.decl.name []).lookup a.owner).any fun n =>
      (e.stored.upper? pc a.index).any (fun i => i + a.width ≤ n)

def Evidence.local (e : Evidence w) (pc : Nat) (a : Access) :=
  ([.callWindow,.simplified,.returned,.preflight,.range,.window,.guardedRange,.fullStore].find?
    (e.supports pc a)).getD .unknown

def Evidence.accepts (e : Evidence w) (pc : Nat) (why : BoundsAt) :=
  (w.proc.code[pc]?.bind Access.atInstr).any fun a => e.supports pc a why

private def decideAt (e : Evidence w) (pc : Nat) (why : BoundsAt) :=
  if why != .unknown && e.accepts pc why then why else BoundsAt.unknown

theorem accepted (e : Evidence w) (claims : Array BoundsAt)
    (hit : (claims.mapIdx (decideAt e))[pc]? = some why) (nonempty : why ≠ .unknown) :
    e.accepts pc why = true := by
  rw [Array.getElem?_mapIdx] at hit
  obtain ⟨claim,_,chosen⟩ := Option.map_eq_some'.mp hit
  unfold decideAt at chosen
  split at chosen
  · subst why; exact (Bool.and_eq_true_iff.mp (by assumption)).2
  · exact (nonempty chosen.symm).elim

/-- Validity is tied to this exact worker, including its guarded and full
    variants. Scalar sites retain one tag each. Loop versions share the
    lazy proof search for local descriptor preservation. -/
structure Table (w : CallBounds.Worker) where
  descriptors : Thunk CallFrame.Plan
  data : Array BoundsAt
  checked : ∃ e : Evidence w, ∀ pc why, data[pc]? = some why → why ≠ .unknown → e.accepts pc why = true

/-- A copied loop may keep an address across local calls even on a
    payload-writing owner. Inspect only formals reached with an indexed
    descriptor and share the result among all schedules of this worker. -/
def descriptors (lookup : CallFrame.Bodies) (p : CheckedProc) : Thunk CallFrame.Plan :=
  Thunk.mk fun _ =>
    let views := Std.HashSet.ofList <| p.code.toList.filterMap fun ins => (Access.atInstr ins).map (·.owner)
    CallFrame.inferFrom (addressBodies lookup) (CallFrame.forwards p.code views.contains)

def validate (e : Evidence w) (claims : Array BoundsAt) : Table w :=
  ⟨descriptors e.basic.bodies.val w.proc,claims.mapIdx (decideAt e),e,fun _ _ => accepted e claims⟩

/-- The plan consumer may use exactly the graph, root and summaries with
    which validation ran. The equality witness is erased. -/
def Table.Issued (t : Table w) (graph : Checked) (root : String) (inputs : InputPlan) (summary : EffectPlan) : Prop :=
  ∃ e claims, t = validate e claims ∧ e.graph = graph ∧ e.extents.root = root ∧
    e.inputs = inputs ∧ e.summary = summary

def Table.at (t : Table w) (pc : Nat) (body : Body) :=
  (t.data[pc]?).any (·.admits body)

theorem Table.witness (t : Table w) (hit : t.at pc body = true) :
    ∃ e : Evidence w, ∃ a why, (w.proc.code[pc]?.bind Access.atInstr) = some a ∧
    t.data[pc]? = some why ∧ why.admits body = true ∧ e.supports pc a why = true := by
  unfold Table.at at hit
  cases row : t.data[pc]? with
  | none => simp [row] at hit
  | some why =>
    simp only [row,Option.any_some] at hit
    have known : why ≠ .unknown := by intro h; simp [h,BoundsAt.admits] at hit
    obtain ⟨e,checked⟩ := t.checked
    have accepts := checked pc why row known
    unfold Evidence.accepts at accepts
    cases source : w.proc.code[pc]?.bind Access.atInstr with
    | none => simp only [source,Option.any_none,Bool.false_eq_true] at accepts
    | some a => exact ⟨e,a,why,rfl,rfl,hit,by simpa only [source,Option.any_some] using accepts⟩

end Elision
end Vive.Core.Optimizer
