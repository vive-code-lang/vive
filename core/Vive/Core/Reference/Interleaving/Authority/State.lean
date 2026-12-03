-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Empty
import Vive.Core.Typing.Rules

/-! Protocol representation at real Core program counters. A call saves
    both a data continuation and the caller's parked grants. A pending
    parallel gate holds the older stack and divides the current grants
    between the two children. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

open Scheduler (Saved)
open Machine (Continuation)
open Typing (Arrives Found exits)

structure Plan (p : Checked) where
  atProc : CheckedProc → Typing.Grants
  faulty : Std.HashSet String
  permits : ∀ q ∈ p.procs, Typing.Protocols p q (atProc q) faulty

def Plan.ofTyping (typed : Typing.WellTyped p name notes) (enabled : Typing.protocols p) : Plan p :=
  ⟨fun q => notes.grants.getD q.decl.name {}, notes.faulty, typed.grants enabled⟩

/-- Static fault information needed when an explicit fault retires a
    whole task: it propagates through ordinary calls, and a scheduled
    worker never faults through a sibling's active grants. -/
def FaultRule (faulty : Std.HashSet String) (q : CheckedProc) (pc : Nat) : Instr → Prop
  | .fault => q.decl.name ∈ faulty
  | .step (.call n ..) .. => n ∈ faulty → q.decl.name ∈ faulty
  | .step .joinStart .. =>
    ∀ s ∈ (Parallel.site q pc).toOption.toList, s.left.name ∉ faulty ∧ s.right.name ∉ faulty
  | _ => True

instance : Decidable (FaultRule faults q pc ins) := by unfold FaultRule; split <;> infer_instance

def FaultAware (plan : Plan p) : Prop :=
  ∀ q ∈ p.procs, let table := plan.atProc q
    ∀ i ∈ List.range q.code.size, table[i]?.isSome → ∀ ins ∈ q.code[i]?.toList, FaultRule plan.faulty q i ins

instance : Decidable (FaultAware plan) := by unfold FaultAware; infer_instance

/-- An entry with no instructions may be a foreign or abstract declaration.
    Its declared grants are represented. Execution inside a nonempty body
    also requires a grant-table entry at the current program counter. -/
structure Point (plan : Plan p) (id : Nat) (g : Store) (d : Territory)
    (q : CheckedProc) (pc : Nat) (x : Local) (cursor : Cursor := none) : Prop where
  member : q ∈ p.procs
  state : ∃ t, Held id d t x g cursor ∧ (q.code.size > 0 → pc < q.code.size ∧ (plan.atProc q)[pc]? = some t)

variable {id : Nat} {p : Checked} {plan : Plan p}

theorem Point.at (member : q ∈ p.procs) (site : Arrives q (plan.atProc q) pc t)
    (held : Held id d t x g cursor) : Point plan id g d q pc x cursor := by
  obtain ⟨bound,_,found,fits⟩ := site
  exact ⟨member, _, held.widen fits, fun _ => ⟨bound,found⟩⟩

theorem Point.start (member : q ∈ p.procs) (held : Held id d q.decl.capabilities.entry.model x g cursor) :
    Point plan id g d q 0 x cursor := by
  by_cases h : 0 < q.code.size
  · exact .at member ((plan.permits q member).2.1 h) held
  · exact ⟨member, _, held, fun pos => (h pos).elim⟩

theorem Point.read (point : Point plan id g d q pc x cursor) (site : q.code[pc]? = some ins) :
    ∃ t, Held id d t x g cursor ∧ Typing.Authorized p q pc (plan.atProc q) plan.faulty t ins := by
  obtain ⟨member,t,held,ask⟩ := point
  have bound := (Array.getElem?_eq_some_iff.mp site).1
  obtain ⟨_,state⟩ := ask (by omega)
  obtain ⟨_,hit,auth⟩ := (plan.permits q member).2.2 pc (List.mem_range.mpr bound) t (by simp [state])
  cases hit.symm.trans site
  exact ⟨t,held,auth⟩

theorem Point.stable (point : Point plan id g d q pc x cursor) (ok : Tolerates id d g v cursor f) :
    Point plan id v d q pc x f := by
  obtain ⟨member,t,held,loc⟩ := point
  exact ⟨member,t,held.stable ok,loc⟩

theorem Point.returns (point : Point plan id g d q pc x cursor) (site : q.code[pc]? = some (.ret ok)) :
    Held id d (exits q.decl ok) x g cursor := by
  obtain ⟨_,held,fits⟩ := point.read site
  exact held.widen fits

theorem Point.fault_rule (point : Point plan id g d q pc x cursor) (site : q.code[pc]? = some ins)
    (aware : FaultAware plan) : FaultRule plan.faulty q pc ins := by
  obtain ⟨member,_,_,ask⟩ := point
  have bound := (Array.getElem?_eq_some_iff.mp site).1
  obtain ⟨_,state⟩ := ask (by omega)
  exact aware q member pc (List.mem_range.mpr bound) (by simp [state]) ins (by simp [site])

theorem Point.faulted (point : Point plan id g d q pc x cursor) (site : q.code[pc]? = some .fault)
    (aware : FaultAware plan) : q.decl.name ∈ plan.faulty ∧ Held id d bare x g cursor := by
  obtain ⟨_,held,fits⟩ := point.read site
  exact ⟨point.fault_rule site aware,held.widen fits⟩

structure Resume (plan : Plan p) (caller callee : CheckedProc) (cut : Standard.Cut)
    (retained : Ctx) (yes no : Nat) : Prop where
  unwind : FaultAware plan → callee.decl.name ∈ plan.faulty →
    caller.decl.name ∈ plan.faulty ∧ Standard.rules.fits retained bare
  ordinary : ∀ ok, Found (Standard.rules.join cut (exits callee.decl ok) retained)
    (Arrives caller (plan.atProc caller) (if ok then yes else no))

structure Join (plan : Plan p) (caller left right : CheckedProc) (cut : Standard.Cut)
    (site : Parallel.Site) : Prop where
  ordinary : FaultAware plan → left.decl.name ∉ plan.faulty ∧ right.decl.name ∉ plan.faulty
  merged : ∀ a b, Found (Standard.rules.join cut (exits left.decl a) (exits right.decl b))
    (Arrives caller (plan.atProc caller) (site.continuation a b))

inductive StackAt (plan : Plan p) (id : Nat) (g : Store) (cursor : Cursor) (base : Territory) (root : CheckedProc) :
    Territory → CheckedProc → List Continuation → List Saved → Prop
  | root : StackAt plan id g cursor base root base root [] []
  | call {k : Continuation} {s : Saved}
      (member : k.caller.proc ∈ p.procs)
      (outer : StackAt plan id g cursor base root d k.caller.proc ks ss)
      (family : (model id).family s.cut d child frame)
      (parked : Held id frame t s.held g cursor)
      (resume : Resume plan k.caller.proc callee s.cut t k.yes k.no) :
      StackAt plan id g cursor base root child callee (k::ks) (s::ss)

abbrev Stack (plan : Plan p) (id : Nat) (g : Store) (base : Territory) (root : CheckedProc)
    (d : Territory) (q : CheckedProc) (ks : List Continuation) (ss : List Saved) (cursor : Cursor := none) :=
  StackAt plan id g cursor base root d q ks ss

namespace Stack
export StackAt (root call)
end Stack

theorem Stack.acted {root : CheckedProc} (stack : Stack plan id g base root d q ks ss cursor) (act : Acts id d g v cursor e) :
    Stack plan id v base root d q ks ss (cursor.advance e) ∧ Acts id base g v cursor e := by
  induction stack with
  | root => exact ⟨.root,act⟩
  | call member _ family parked resume ih =>
    obtain ⟨parent,tol⟩ := act.left family
    obtain ⟨outer,change⟩ := ih parent
    exact ⟨.call member outer family (parked.stable tol) resume, change⟩

theorem Stack.stable {root : CheckedProc} (stack : Stack plan id g base root d q ks ss cursor) (ok : Tolerates id base g v cursor f) :
    Stack plan id v base root d q ks ss f ∧ Tolerates id d g v cursor f := by
  induction stack with
  | root => exact ⟨.root,ok⟩
  | call member _ family parked resume ih =>
    obtain ⟨outer,change⟩ := ih
    obtain ⟨child,tol⟩ := change.descend family
    exact ⟨.call member outer family (parked.stable tol) resume,child⟩

theorem Stack.unwind {root : CheckedProc} (stack : Stack plan id g base root d q ks ss cursor)
    (aware : FaultAware plan) (valid : (model id).world g)
    (failure : q.decl.name ∈ plan.faulty ∧ Held id d bare x g cursor) :
    root.decl.name ∈ plan.faulty ∧ Held id base bare x g cursor := by
  induction stack with
  | root => exact failure
  | call _ _ family parked resume ih =>
    obtain ⟨parent,empty⟩ := resume.unwind aware failure.1
    exact ih ⟨parent, failure.2.unwind (parked.widen empty) family valid⟩

/-- Authority follows the active branches. At a join the parent's copy
    of the current grants is inactive until the children finish. The
    parent retains only the grants of its older call frames. -/
inductive ReadyAt (plan : Plan p) (id : Nat) (g : Store) (cursor : Cursor) : Territory → CheckedProc → Task → Prop
  | active {a : Activation}
      (stack : Stack plan id g base root d a.frame.proc a.stack a.saved cursor)
      (point : Point plan id g d a.frame.proc a.frame.pc a.held cursor) :
      ReadyAt plan id g cursor base root (.active a)
  | done (held : Held id d (exits root.decl ok) x g cursor) :
      ReadyAt plan id g cursor d root (.returned (.returned ok slots) x banks)
  | fault (unwind : FaultAware plan → root.decl.name ∈ plan.faulty ∧ Held id d bare x g cursor) :
      ReadyAt plan id g cursor d root (.returned (.fault msg) x banks)
  | joining {a : Activation}
      (member : a.frame.proc ∈ p.procs)
      (stack : Stack plan id g base root d a.frame.proc a.stack a.saved cursor)
      (family : (model id).family cut d l r)
      (join : Join plan a.frame.proc lp rp cut site)
      (left : ReadyAt plan id g cursor l lp lt)
      (right : ReadyAt plan id g cursor r rp rt) :
      ReadyAt plan id g cursor base root (.joining a site cut lt rt)

abbrev Ready (plan : Plan p) (id : Nat) (g : Store) (d : Territory)
    (q : CheckedProc) (task : Task) (cursor : Cursor := none) :=
  ReadyAt plan id g cursor d q task

namespace Ready
export ReadyAt (active done fault joining)
end Ready

theorem Ready.stable (h : Ready plan id g d q task cursor) (ok : Tolerates id d g v cursor f) :
    Ready plan id v d q task f := by
  induction h with
  | active stack point =>
    obtain ⟨stack,change⟩ := stack.stable ok
    exact .active stack (point.stable change)
  | done held => exact .done (held.stable ok)
  | fault unwind => exact .fault fun aware => ⟨(unwind aware).1,(unwind aware).2.stable ok⟩
  | joining member stack family join _ _ il ir =>
    obtain ⟨stack,change⟩ := stack.stable ok
    obtain ⟨l,r⟩ := change.descend family
    exact .joining member stack family join (il l) (ir r)

theorem Ready.returned (h : Ready plan id g d q (.returned (.returned b slots) x banks) cursor) :
    Held id d (exits q.decl b) x g cursor := by
  cases h; assumption

theorem Ready.faulted (h : Ready plan id g d q (.returned (.fault msg) x banks) cursor) (aware : FaultAware plan) :
    q.decl.name ∈ plan.faulty ∧ Held id d bare x g cursor := by
  cases h with | fault unwind => exact unwind aware

theorem Ready.enter (member : q ∈ p.procs) (held : Held id d q.decl.capabilities.entry.model x g cursor) :
    Ready plan id g d q (.active {frame := Machine.frame q args, held := x, banks}) cursor :=
  .active .root (.start member held)

theorem Ready.initial (member : q ∈ p.procs) (g : Runtime.Service.Grants)
    (entry : q.decl.capabilities.entry.model = g.entry)
    (cursor : Cursor := none) (fromStart : ∀ s ∈ cursor, s = .fresh := by simp) :
    Ready plan id g.shared g.territory q (.active {frame := Machine.frame q args, held := g.initial id, banks}) cursor := by
  have count := congrArg (fun t : Ctx => t.1.1.length) entry
  simp only [IR.Grants.model, Runtime.Service.Grants.entry, List.length_nil, List.length_replicate] at count
  have held : Held id g.territory g.entry (g.initial id) g.shared cursor := by
    refine ⟨by simp [Runtime.Service.Grants.territory, ← count], Model.Scheduler.initialized g id, ?_⟩
    intro s atStart owns
    cases fromStart s atStart
    cases grant : g.transaction
    · simp [Runtime.Service.Grants.territory, Runtime.Service.granted,grant] at owns
    · exact ⟨by simp [Runtime.Service.Grants.entry, Runtime.Service.granted,grant, Interface.Settlement.Session.ty],rfl⟩
  exact .enter member (entry ▸ held)

namespace ReadyAt
export Ready (stable returned faulted)
end ReadyAt

end Vive.Core.Reference.Interleaving.Authority
