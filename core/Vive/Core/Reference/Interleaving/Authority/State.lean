-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Model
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

/-- An entry with no instructions may be a foreign or abstract declaration.
    Its declared grants are represented. Execution inside a nonempty body
    also requires a grant-table entry at the current program counter. -/
structure Point (plan : Plan p) (id : Nat) (g : Store) (d : Territory)
    (q : CheckedProc) (pc : Nat) (x : Local) : Prop where
  member : q ∈ p.procs
  state : ∃ t, Held id d t x g ∧ (q.code.size > 0 → pc < q.code.size ∧ (plan.atProc q)[pc]? = some t)

variable {id : Nat} {p : Checked} {plan : Plan p}

theorem Point.at (member : q ∈ p.procs) (site : Arrives q (plan.atProc q) pc t)
    (held : Held id d t x g) : Point plan id g d q pc x := by
  obtain ⟨bound,_,found,fits⟩ := site
  exact ⟨member, _, held.widen fits, fun _ => ⟨bound,found⟩⟩

theorem Point.start (member : q ∈ p.procs) (held : Held id d q.decl.capabilities.entry.model x g) :
    Point plan id g d q 0 x := by
  by_cases h : 0 < q.code.size
  · exact .at member ((plan.permits q member).2.1 h) held
  · exact ⟨member, _, held, fun pos => (h pos).elim⟩

theorem Point.read (point : Point plan id g d q pc x) (site : q.code[pc]? = some ins) :
    ∃ t, Held id d t x g ∧ Typing.Authorized p q pc (plan.atProc q) plan.faulty t ins := by
  obtain ⟨member,t,held,ask⟩ := point
  have bound := (Array.getElem?_eq_some_iff.mp site).1
  obtain ⟨_,state⟩ := ask (by omega)
  obtain ⟨_,hit,auth⟩ := (plan.permits q member).2.2 pc (List.mem_range.mpr bound) t (by simp [state])
  cases hit.symm.trans site
  exact ⟨t,held,auth⟩

theorem Point.stable (point : Point plan id g d q pc x) (ok : (model id).tolerates d g v) :
    Point plan id v d q pc x := by
  obtain ⟨member,t,held,loc⟩ := point
  exact ⟨member,t,held.stable ok,loc⟩

theorem Point.returns (point : Point plan id g d q pc x) (site : q.code[pc]? = some (.ret ok)) :
    Held id d (exits q.decl ok) x g := by
  obtain ⟨_,held,fits⟩ := point.read site
  exact held.widen fits

def Resume (plan : Plan p) (caller callee : CheckedProc) (cut : Standard.Cut)
    (retained : Ctx) (yes no : Nat) : Prop :=
  ∀ ok, Found (Standard.rules.join cut (exits callee.decl ok) retained)
    (Arrives caller (plan.atProc caller) (if ok then yes else no))

def Join (plan : Plan p) (caller left right : CheckedProc) (cut : Standard.Cut)
    (site : Parallel.Site) : Prop :=
  ∀ a b, Found (Standard.rules.join cut (exits left.decl a) (exits right.decl b))
    (Arrives caller (plan.atProc caller) (site.continuation a b))

inductive Stack (plan : Plan p) (id : Nat) (g : Store) (base : Territory) (root : CheckedProc) :
    Territory → CheckedProc → List Continuation → List Saved → Prop
  | root : Stack plan id g base root base root [] []
  | call {k : Continuation} {s : Saved}
      (member : k.caller.proc ∈ p.procs)
      (outer : Stack plan id g base root d k.caller.proc ks ss)
      (family : (model id).family s.cut d child frame)
      (parked : Held id frame t s.held g)
      (resume : Resume plan k.caller.proc callee s.cut t k.yes k.no) :
      Stack plan id g base root child callee (k::ks) (s::ss)

theorem Stack.acted {root : CheckedProc} (stack : Stack plan id g base root d q ks ss) (act : (model id).acts d g v) :
    Stack plan id v base root d q ks ss ∧ (model id).acts base g v := by
  induction stack with
  | root => exact ⟨.root,act⟩
  | call member _ family parked resume ih =>
    obtain ⟨parent,tol⟩ := (laws id).left family act
    obtain ⟨outer,change⟩ := ih parent
    exact ⟨.call member outer family (parked.stable tol) resume, change⟩

theorem Stack.stable {root : CheckedProc} (stack : Stack plan id g base root d q ks ss) (ok : (model id).tolerates base g v) :
    Stack plan id v base root d q ks ss ∧ (model id).tolerates d g v := by
  induction stack with
  | root => exact ⟨.root,ok⟩
  | call member _ family parked resume ih =>
    obtain ⟨outer,change⟩ := ih
    obtain ⟨child,tol⟩ := (laws id).descend family change
    exact ⟨.call member outer family (parked.stable tol) resume,child⟩

/-- Authority follows the active branches. At a join the parent's copy
    of the current grants is inactive until the children finish. The
    parent retains only the grants of its older call frames. -/
inductive Ready (plan : Plan p) (id : Nat) (g : Store) : Territory → CheckedProc → Task → Prop
  | active {a : Activation}
      (stack : Stack plan id g base root d a.frame.proc a.stack a.saved)
      (point : Point plan id g d a.frame.proc a.frame.pc a.held) :
      Ready plan id g base root (.active a)
  | done (held : Held id d (exits root.decl ok) x g) :
      Ready plan id g d root (.returned (.returned ok slots) x banks)
  | fault : Ready plan id g d root (.returned (.fault msg) x banks)
  | joining {a : Activation}
      (member : a.frame.proc ∈ p.procs)
      (stack : Stack plan id g base root d a.frame.proc a.stack a.saved)
      (family : (model id).family cut d l r)
      (join : Join plan a.frame.proc lp rp cut site)
      (left : Ready plan id g l lp lt)
      (right : Ready plan id g r rp rt) :
      Ready plan id g base root (.joining a site cut lt rt)

theorem Ready.stable (h : Ready plan id g d q task) (ok : (model id).tolerates d g v) :
    Ready plan id v d q task := by
  induction h with
  | active stack point =>
    obtain ⟨stack,change⟩ := stack.stable ok
    exact .active stack (point.stable change)
  | done held => exact .done (held.stable ok)
  | fault => exact .fault
  | joining member stack family join _ _ il ir =>
    obtain ⟨stack,change⟩ := stack.stable ok
    obtain ⟨l,r⟩ := (laws id).descend family change
    exact .joining member stack family join (il l) (ir r)

theorem Ready.returned (h : Ready plan id g d q (.returned (.returned b slots) x banks)) :
    Held id d (exits q.decl b) x g := by
  cases h; assumption

theorem Ready.enter (member : q ∈ p.procs) (held : Held id d q.decl.capabilities.entry.model x g) :
    Ready plan id g d q (.active {frame := Machine.frame q args, held := x, banks}) :=
  .active .root (.start member held)

theorem Ready.initial (member : q ∈ p.procs) (g : Runtime.Service.Grants)
    (entry : q.decl.capabilities.entry.model = g.entry) :
    Ready plan id g.shared g.territory q (.active {frame := Machine.frame q args, held := g.initial id, banks}) := by
  have count := congrArg (fun t : Ctx => t.1.1.length) entry
  simp only [IR.Grants.model, Runtime.Service.Grants.entry, List.length_nil, List.length_replicate] at count
  have held : Held id g.territory g.entry (g.initial id) g.shared :=
    ⟨by simp [Runtime.Service.Grants.territory, ← count], Model.Scheduler.initialized g id⟩
  exact .enter member (entry ▸ held)

end Vive.Core.Reference.Interleaving.Authority
