-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Workers.Required
import ViveProofs.Surface.Emission.Pipeline

/-! Every solved request in a checked pipeline identifies a statement
    worker in its defining unit. The selected physical layout and
    the materialized primary procedure carry its physical symbol. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (RequiredUnits)
open Vive.Surface.Package.RequiredUnits (instanceSymbol)
open Templates (key Worker Report Argument Occurrence Input)
open ViveProofs.Surface.Emission (StatementBody Primary Found Home Layouts Selected)
open Vive.Core.Result (bind_ok)

theorem has_statements (w : Worker env ts log k n f) : StatementBody f := by
  obtain ⟨_,_,_,_,_,_,body,_,_,_,closed⟩ := w.instance_.1
  unfold StatementBody
  rw [closed]
  exact ⟨_,body,rfl,rfl⟩

theorem home (w : Worker env (Templates.schemes env units) log k n f) : Home units f.path := by
  obtain ⟨⟨p,u⟩,mem,d,_,_,hit⟩ := Templates.source_of_scheme w.found
  obtain ⟨⟨fn,b⟩,_,eq⟩ := Option.map_eq_some.mp hit
  rw [w.path,←eq]
  exact ⟨u,mem⟩

def Requests (required : RequiredUnits) (p : Pipeline) (first : Problem) (s : Instances) (q : Problem) (log : List Occurrence) :=
  Report p.units (workList p.units) (Templates.schemes first.env p.units) required.names first s q log p.checked.functions

theorem checked_units (pass : Pipeline.checkUnits units imports provider pub ext one refusal params = .ok p) :
    p.units = units := by
  unfold Pipeline.checkUnits at pass
  repeat' first
    | (cases Except.ok.inj pass; rfl)
    | obtain ⟨_,_,pass⟩ := bind_ok pass
    | split at pass
    | dsimp only at pass

theorem requests {req : RequiredUnits} (pass : Pipeline.checkUnits units imports provider req.names ext one refusal params = .ok p) :
    ∃ first s q log, Requests req p first s q log := by
  obtain ⟨_,checker,s,q,log,_,init,report⟩ := Templates.checkUnits_instances pass
  refine ⟨checker.problem,s,q,log,?_⟩
  rwa [Requests,checked_units pass,(Headers.prepared init).env]

structure Job (p : Pipeline) (first : Problem) (s : Instances) (q : Problem) (log : List Occurrence)
    (call : TemplateCall) (a : Ty) (n : String) (f : CheckedFunction) : Prop where
  solved : Argument q call a
  key : s.names[Templates.key call a]? = some n
  position : p.checked.functions[(workList p.units).size + Templates.suffix n]? = some f
  worker : Worker first.env (Templates.schemes first.env p.units) log (Templates.key call a) n f

theorem Requests.job (h : Requests req p first s q log) (mem : call ∈ q.templateCalls) :
    ∃ a n f, Job p first s q log call a n f := by
  obtain ⟨c,hit,rfl⟩ := (h.complete.contains _).mp mem
  have arg := h.complete.2.arguments _ hit
  have known_ := h.complete.2.origins.named _ hit
  obtain ⟨f,pos,w⟩ := h.published.worker _ _ known_
  exact ⟨c.argument,c.worker,f,arg,known_,pos,w⟩

theorem Job.member (h : Job p first s q log call a n f) : f ∈ p.checked.functions := Array.mem_of_getElem? h.position

theorem Requests.reserved (h : Requests req p first s q log) (job : Job p first s q log call a n f) :
    '$' ∈ f.decl.name.text.toList := by
  obtain ⟨i,_,eq⟩ := h.published.numbered.source _ _ job.key
  rw [job.worker.name,←eq]
  unfold Templates.generated
  simp

theorem Requests.same (h : Requests req p first s q log) (a : f ∈ p.checked.functions) (b : g ∈ p.checked.functions)
    (name : f.decl.name.text = g.decl.name.text) : req.symbol consumer targets f = req.symbol consumer targets g := by
  unfold RequiredUnits.symbol
  rw [h.origins _ a,h.origins _ b,name]

def physical (req : RequiredUnits) (consumer : String) (call : TemplateCall) (n : String) :=
  instanceSymbol (owner req consumer call.template.text) n

theorem Requests.layout (h : Requests req p first s q log) (c : Job p first s q log call a n f)
    (consumer targets) (visible : String → Bool) :
    Selected (p.layouts (req.symbol consumer targets) (fun f => visible f.decl.name.text)) f.decl.name.text
      (physical req consumer call n) (!visible f.decl.name.text) := by
  have eq : req.symbol consumer targets f = physical req consumer call n := naming req consumer targets c.worker
  rw [←eq]
  exact Surface.Emission.layout p _ _ c.member (fun g mem key => ⟨h.same mem c.member key,congrArg visible key⟩)

theorem Job.lowered (c : Job p first s q log call a n f) (units : p'.units = p.units)
    (kept : f ∈ p'.checked.functions) (pick : Selected frames f.decl.name.text name private_)
    (pass : Pipeline.lowerUnits p' frames = .ok rows) :
    ∃ l d, l.name = name ∧ l.isPrivate = private_ ∧ Primary p' frames f l d ∧ Found rows f.path d := by
  obtain ⟨l,d,one,stored⟩ := Surface.Emission.primary pass kept (has_statements c.worker) (by rw [units]; exact home c.worker)
  obtain ⟨_,hit,named,priv⟩ := pick
  cases Option.some.inj (one.selected.symm.trans hit)
  exact ⟨l,d,named,priv,one,stored⟩

theorem Requests.lowered (h : Requests req p first s q log) (mem : call ∈ q.templateCalls)
    (consumer targets) (visible : String → Bool)
    (names : frames = p.layouts (req.symbol consumer targets) (fun f => visible f.decl.name.text))
    (pass : p.lowerUnits frames = .ok rows) :
    ∃ a n f l d, Job p first s q log call a n f ∧ l.name = physical req consumer call n ∧
      l.isPrivate = (!visible n) ∧ Primary p frames f l d ∧ Found rows f.path d := by
  obtain ⟨a,n,f,job⟩ := h.job mem
  have assigned := h.layout job consumer targets visible
  rw [←names] at assigned
  obtain ⟨l,d,key,private_,origin,entry⟩ := job.lowered rfl job.member assigned pass
  rw [job.worker.name] at private_
  exact ⟨a,n,f,l,d,job,key,private_,origin,entry⟩

end ViveProofs.Inference.Package.Workers
