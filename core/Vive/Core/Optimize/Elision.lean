-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Table
import Vive.Core.Optimize.Elision.Flow
import Vive.Core.Optimize.Loops.Incoming
import Vive.Core.Optimize.Loops.Summary

/-! Assemble and validate bounds decisions after call specialization. -/
namespace Vive.Core.Optimizer.Elision

def Simple.bits (b : Simple p graph inputs) : Array Bool :=
  let pcs := b.sites.get.pcs
  if pcs.isEmpty then #[] else p.code.mapIdx fun pc _ => pcs.contains pc

def AddressPlan.prepare (graph : Checked) (inputs : InputPlan) (request : Unit → List CallFrame.Formal) :
    AddressPlan graph inputs :=
  let lookup := CallFrame.bodies graph
  ⟨⟨lookup,rfl⟩,Frames.infer lookup inputs request,request,rfl⟩

/-- Pool requests from indexed workers. Each callee's forwarding graph is
    solved on the first address query that needs one of its positions. -/
def AddressPlan.indexed (graph : Checked) (inputs : InputPlan) : AddressPlan graph inputs :=
  AddressPlan.prepare graph inputs fun _ => graph.procs.flatMap fun p =>
    if p.code.any (fun ins => (Access.atInstr ins).isSome) then Frames.requests inputs p else []

/-- Ask the certificate search about the final address of each access. -/
def start (p : CheckedProc) (graph : Checked) (inputs : InputPlan) (enabled : Bool)
    (plan : AddressPlan graph inputs := AddressPlan.prepare graph inputs fun _ => Frames.requests inputs p)
    (observe := false) : Simple p graph inputs :=
  ⟨plan,Thunk.mk fun _ => Id.run do
    unless enabled do return {}
    let mut claims := #[]
    let mut extentUses := Array.replicate p.decl.args.length 0
    for h : pc in [:p.code.size] do
      let ins := p.code[pc]
      if let .step (.len _ v) .. := ins then extentUses := extentUses.modify v (·+1)
      if let some a := Access.atInstr ins then
        claims := claims.push pc
        if a.kind == .bytes then extentUses := extentUses.modify a.owner (·+1)
    -- An incoming byte view can be empty. Without a length read or
    -- another access, no ordinary edge supplies its required extent.
    claims := claims.filter fun pc => match Access.atInstr p.code[pc]! with
      | some ⟨.bytes,v,_,_⟩ => extentUses[v]? != some 1
      | _ => true
    return selectSites p plan.frames {} {} claims observe⟩

/-- A proposed stride supplies a multiplier only. Checking on the real
    incoming edges establishes induction even if discovery missed a path. -/
def hintsOf (facts : Array (Loops.Facts p)) : Hints :=
  facts.foldl (init := {}) fun hints f =>
    match f.trip with
    | none => hints
    | some t => hints.insert t.test (f.accesses.toList.map (·.step.natAbs)).eraseDups

def incoming (graph : Checked) (root : String) (inputs : InputPlan) (claims : Loops.ExtentIndex) :
    Incoming graph inputs :=
  ⟨root,Loops.validateExtents graph root inputs claims,Loops.Incoming.floors,Loops.validated_extents ..⟩

def Evidence.withLoops (e : Evidence w) (gaps : GapPlan.Plan w.proc) (facts : Array (Loops.Facts w.proc))
    (claims : Std.HashSet Nat) : Evidence w :=
  -- Loop proposals include borrowed cells. Only ordinary indexed accesses
  -- have a goal in this table.
  let pcs := if claims.isEmpty then #[] else claims.toArray
  let ordinary := pcs.any fun pc => (w.proc.code[pc]?.bind Access.atInstr).isSome
  {e with gaps, entries := if ordinary then
    selectSites w.proc e.basic.frames {} (hintsOf facts) pcs else {}}

def Evidence.local (e : Evidence w) (pc : Nat) (a : Access) :=
  ([.callWindow,.simplified,.returned,.preflight,.range,.window,.guardedRange,.fullStore].find?
    (e.supports pc a)).getD .unknown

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

end Vive.Core.Optimizer.Elision
