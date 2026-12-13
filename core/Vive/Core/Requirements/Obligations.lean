-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Inference
import Vive.Core.Requirements.Permissions
import Vive.Core.Result.Lists

/-! Local and transitive structural duties of a successful inference.
    A retained slot needs a disposer for a faulting call. An abstract
    conditional call propagates its guard until its effect is decided. -/
namespace Vive.Core.Requirements

open Typing (Duty Permit)

def Property.duty : Property → Duty
  | .duplicate => .copy
  | .forget => .forget
  | .dispose => .dispose
  | .key => .key
  | .order => .order
  | .cObject => .object
  | .integer => .integer
  | .floating => .floating
  | .mobile => .mobile
  | .sharedElement => .share

@[simp] theorem Property.duty_property (k : Property) : k.duty.property = k := by cases k <;> rfl
@[simp] theorem duty_round (k : Duty) : k.property.duty = k := by cases k <;> rfl

def settles (ctx : Context) (caller : String) (app : ProcInstance) : Bool :=
  match ctx.faults.callEffect app.name app.types with
  | .safe => false
  | .excluded => true
  | .conditional => ctx.isConcrete caller

def immediate (ctx : Context) (caller : String) : Predicate → Option Permit
  | .property k t => some (k.duty,t)
  | .disposeOnFault app t => if settles ctx caller app then some (.dispose,t) else none
  | _ => none

private theorem verified (ok : reduce ctx n ⟨.property k t,loc,reason,body⟩ = .ok fs) : Valid ctx.program.records k.duty t := by
  obtain ⟨deps,h,_⟩ := property_reduced (facts := fs) rfl ok (fun _ m => m)
  simp only [Valid,Property.duty_property,h,Option.isSome_some]

theorem checked_duty (ok : reduce ctx n u = .ok fs) (used : immediate ctx n u.goal = some a) :
    Valid ctx.program.records a.1 a.2 := by
  obtain ⟨g,loc,reason,body⟩ := u
  cases g <;> simp only [immediate] at used <;> try contradiction
  case property =>
    cases Option.some.inj used
    exact verified ok
  case disposeOnFault app ty =>
    split at used <;> try contradiction
    rename_i now
    cases Option.some.inj used
    have read_ : reduce ctx n ⟨.property .dispose ty,loc,reason,body⟩ = .ok fs := by
      cases e : ctx.faults.callEffect app.name app.types <;> simp_all [settles,reduce]
    exact verified read_

def localUses (ctx : Context) (q : CheckedProc) :=
  let sites := (q.filterMapReachable (select ctx.procs ctx.faults)).toOption.getD []
  let parallel := ctx.workers.elim (.ok []) fun _ => Parallel.requirements ctx.program q
  initialUses ctx q ++ parallel.toOption.getD [] ++ sites.flatMap (Site.uses q ctx.program) ++
    (objectUses ctx q sites).toOption.getD []

theorem prepared_all (ok : prep ctx q = .ok row) (used : u ∈ localUses ctx q) :
    ∃ fs, reduce ctx q.decl.name u = .ok fs ∧ fs ⊆ row.roots := by
  obtain ⟨sites,read_,ok⟩ := Result.bind_ok ok
  obtain ⟨parallel,had,ok⟩ := Result.bind_ok ok
  obtain ⟨objects,got,ok⟩ := Result.bind_ok ok
  obtain ⟨rows,reduced,report⟩ := Result.bind_ok ok
  cases Except.ok.inj report
  change ctx.workers.elim (.ok []) (fun _ => Parallel.requirements ctx.program q) = .ok parallel at had
  simp only [localUses,read_,had,got,Except.toOption,Option.getD_some] at used
  obtain ⟨fs,h,yes⟩ := Result.mapM_keeps reduced used
  exact ⟨fs,yes,fun _ m => List.mem_flatten.mpr ⟨_,h,m⟩⟩

theorem propagated_duty (ran : Call.forward c ctx f = .ok fs) (member : pred ∈ c.actuals f.use.goal)
    (checked_ : immediate ctx c.caller pred = some v) : Valid ctx.program.records v.1 v.2 := by
  obtain ⟨_,ok,_⟩ := Result.bind_ok ran
  obtain ⟨_,_,reduced⟩ := Result.mapM_keeps ok member
  exact checked_duty reduced checked_

namespace Inference

variable (r : Inference p instances seeds table)

def localDuties (q : CheckedProc) :=
  (localUses r.ctx q).filterMap fun u => immediate r.ctx q.decl.name u.goal

def forwarded (f : Fact) :=
  (r.graph.callers[f.procedure]?.getD []).flatMap fun c =>
    (c.actuals f.use.goal).filterMap (immediate r.ctx c.caller)

def duties := p.procs.flatMap r.localDuties ++ r.facts.flatMap r.forwarded

theorem at_source (proc : q ∈ p.procs) (used : u ∈ localUses r.ctx q)
    (claim : immediate r.ctx q.decl.name u.goal = some v) : Valid p.records v.1 v.2 := by
  obtain ⟨_,_,prepared_⟩ := Result.mapM_keeps r.prepared proc
  obtain ⟨_,done,_⟩ := prepared_all prepared_ used
  exact checked_duty done claim

theorem at_call (used : f ∈ r.facts) (caller : c ∈ r.graph.callers[f.procedure]?.getD [])
    (actual : a ∈ c.actuals f.use.goal) (claim : immediate r.ctx c.caller a = some v) : Valid p.records v.1 v.2 := by
  obtain ⟨_,ok,_⟩ := (Graph.solution r.found).1.atCall used caller
  exact propagated_duty ok actual claim

theorem valid (used : v ∈ r.duties) : Valid p.records v.1 v.2 := by
  rcases List.mem_append.mp used with direct | later
  · obtain ⟨q,hq,m⟩ := List.mem_flatMap.mp direct
    obtain ⟨u,hit,got⟩ := List.mem_filterMap.mp m
    exact r.at_source hq hit got
  obtain ⟨f,h,m⟩ := List.mem_flatMap.mp later
  obtain ⟨call,edge,m⟩ := List.mem_flatMap.mp m
  obtain ⟨arg,used_,got⟩ := List.mem_filterMap.mp m
  exact r.at_call h edge used_ got

/-- One finite closed assignment covers all local checks and the
    concrete structural duties produced by transitive substitutions. -/
theorem authorized (growth : Typing.Nominals.Admitted p.records) :
    Typing.Contracts.Authorizes p.records r.duties :=
  authorizes growth _ fun _ h => r.valid h

end Inference
end Vive.Core.Requirements
