-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Written
import ViveProofs.Effects.Environment.Declarations.Prepared
import ViveProofs.Effects.Api.Frontend
import ViveProofs.Inference.Persistence.Written

/-! The driver selects a concrete, explicitly typed linked
    declaration at its public spelling. Its checked row recovers
    the written types, modes and bound of this declaration. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

open Inference Inference.Persistence
open Environment.Declarations (compute erase groups)
open Elaboration (workList)

def Exposes (l : Linked) (n : String) (sig : Form) :=
  ∃ w ∈ workList l.units, l.publicNames[n]? = some w.decl.name.text ∧ Written.Explicit w.function ∧ form w.function = sig

theorem work_names (load : ModuleGraph.restore c docs = .ok graph) (ok : Frontend.admit graph provider opts = .ok front)
    (ordinary : front.operations = none) : Link.DistinctNames (Link.workNames (workList front.linked.units)) := by
  obtain ⟨_,_,expanded,linked,_,units,_⟩ := prepared_units ok ordinary
  rw [units]
  exact Link.linked_distinct (Link.expanded_identifiers load expanded) linked

theorem written_row (h : Phases us ext pub env raw marked out) (names : Link.DistinctNames (Link.workNames (workList us)))
    (mem : w ∈ workList us) (explicit : Written.Explicit w.function) :
    ∃ f ∈ out.functions, f.decl = w.decl ∧ Reflects env (form w.function) f := by
  have bodies := (admitted_bodies h.checked).trans h.same.bodies
  have adm : Admits us ext pub out := ⟨env,h.admits⟩
  have table := Written.claimed h.prepared bodies names (fun _ got _ fn => Persistence.admitted_listed adm got fn)
  obtain ⟨g,hit,src,_⟩ := Persistence.checkPrepared_emitted h.prepared mem
  obtain ⟨f,here,eq⟩ := bodies.member hit
  have label := (body_fields eq).1.trans src
  have same := table.row w mem f here (congrArg (fun d => d.name.text) label)
  exact ⟨f,here,label,reflects (label.symm ▸ ((Generation.work_iff ..).mp mem).function) (same.exact explicit)⟩

structure Inspected (root : String) (p : Program) (o : Program.LoadOptions) : Prop where
  name : (Driver.interface p o).moduleName = root
  provider : p.provider = none
  types : compute {} (groups p.linked.units) = .ok (erase p.checked.types)
  free : p.checked.types.residentInputs = {}
  selects : ∀ n s, Exposes p.linked n s → ∃ f, Selected (Driver.interface p o) (some n) n f ∧ Reflects p.checked.types s f

theorem inspected {p : Program} (load : ModuleGraph.restore c docs = .ok graph)
    (ok : Frontend.admit graph none opts = .ok p.toFrontend) (ordinary : p.operations = none) : Inspected graph.root p cfg := by
  have inv := invocation ok ordinary
  obtain ⟨e,raw,marked,h,read,same,free⟩ := Environment.Declarations.ordinary ok ordinary
  refine ⟨?_,inv.provider,?_,free,?_⟩
  · obtain ⟨u,first,_,root⟩ := (Parser.Capture.restore_provenance load).entry
    change p.graph.modules[0]!.parsed.name.text = _
    obtain ⟨live,at_⟩ := Array.getElem?_eq_some_iff.mp first
    rw [inv.graph_,getElem!_pos graph.modules 0 live,at_,root]
  · rw [same]; exact read
  rintro n s ⟨w,mem,pub,wrote,rfl⟩
  obtain ⟨f,here,decl,r⟩ := written_row h (work_names load ok ordinary) mem wrote
  have key : p.linked.publicNames[n]? = some f.decl.name.text := by rw [decl]; exact pub
  refine ⟨f,selects (i := Driver.interface p cfg) (Link.restored_distinct load ok) (Link.restored_separate load ok)
    here key (.inr rfl),?_,r.modes_,r.bound_⟩
  rw [same]
  exact r.signature

end ViveProofs.Effects.Api.Edits
