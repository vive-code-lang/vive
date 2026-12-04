-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Resources
import ViveProofs.ABI.Resources.Execution
import ViveProofs.ABI.Inputs
import ViveProofs.Exports.Emission
import ViveProofs.Exports.Source

/-! Bind the resource release theorem to physical input files, the
selected callable and its actual emitted C declarations. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources
open Vive.Core.Reference (Value)

open Vive.Core
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.Rendered.Resources (Destructor)
open Vive.C.Mapped.Owners.Runtime (Checked)
open ViveProofs.ABI.Mapped.Owners (Paired)

structure File (files : Vive.Source.Files) (root : String) (req : Request) (ty : Ty) where
  source : Vive.Core.Checked
  built : Vive.Compiler.fromFiles files = .ok source
  graph : Vive.Core.Checked
  selected : ∃ names, source.reachableNamed root = .ok (graph,names)
  entry : Native.Callable
  prepared : req.prepare graph root = .ok entry
  product : Vive.C.Export
  issued : req.emit source root = .ok product
  dtor : Destructor (Vive.C.Resources.read product.unit.declarations) entry.lowering ty

def verifyFiles (files : Vive.Source.Files) (root : String) (ty : Ty) (req : Request := {symbol := "vive_entry"}) :
    Result (File files root req ty) := do
  let ⟨p,source⟩ ← Inputs.get (Vive.Compiler.fromFiles files)
  let ⟨(g,names),selected⟩ ← Inputs.get (p.reachableNamed root)
  let ⟨e,ready⟩ ← Inputs.get (req.prepare g root)
  let ⟨code,issued⟩ ← Inputs.get (req.emit p root)
  let match_ ← Vive.Compiler.Rendered.Resources.inspect (Vive.C.Resources.read code.unit.declarations) e.lowering ty
  return ⟨p,source,g,⟨names,selected⟩,e,ready,code,issued,match_⟩

open Vive.Compiler.Rendered.Resources (selection inspectAll)

theorem of_selection (compiled : Vive.Compiler.fromFiles files = .ok source)
    (selected : source.reachableNamed root = .ok (graph,names)) (ready : req.prepare graph root = .ok entry)
    (issued : req.emit source root = .ok product)
    (ok : (inspectAll (Vive.C.Resources.read product.unit.declarations) entry.lowering).all (·.checked.isOk))
    (member : ty ∈ selection entry.lowering) :
    ∃ f : File files root req ty, f.product = product ∧ f.entry = entry := by
  obtain ⟨dtor,_⟩ := Vive.Compiler.Rendered.Resources.complete ok member
  exact ⟨⟨source,compiled,graph,⟨names,selected⟩,entry,ready,product,issued,dtor⟩,rfl,rfl⟩

variable (f : File files root req ty)

theorem File.emission : Exports.Emission req f.source f.graph root f.entry f.product := by
  obtain ⟨graph,_,entry,chosen,sent⟩ := Exports.emission f.issued
  obtain ⟨_,hit⟩ := f.selected
  have same := (Prod.mk.inj (Except.ok.inj (chosen.symm.trans hit))).1
  subst graph
  have value := Except.ok.inj (sent.prepared.symm.trans f.prepared)
  subst entry
  exact sent

def Declared (unit : Vive.C.TranslationUnit) (part : Vive.C.Scalar.Tokens) :=
  ∃ text, Exports.Occurs text unit.render ∧
    ∃ before after_, Vive.C.Scalar.Lexer.tokenize text = some (before ++ part ++ after_)

private theorem occurs {unit : Vive.C.TranslationUnit} (h : Issued unit.declarations p) : Declared unit p := by
  obtain ⟨text,decl,rest⟩ := h
  have found : text ∈ unit.declarations ++ unit.definitions := List.mem_append_left _ decl
  exact ⟨text,Exports.inUnit {declarations := [],definitions := unit.declarations ++ unit.definitions} found,rest⟩

theorem File.declarations :
    (∃ part, Declared f.product.unit part ∧ typedef part = some (f.entry.lowering.layout.ctype ty,f.dtor.declaration)) ∧
    (∃ part, Location.get? f.product.unit.declarations f.dtor.location = some part ∧ Declared f.product.unit part ∧
      ∃ rest, part = f.dtor.fn.header ++ rest ∧
      Vive.C.Destructors.Sequence action rest f.dtor.fn.body [.symbol "}"]) := by
  obtain ⟨p,member,decl⟩ := type_issued f.dtor.parsed
  obtain ⟨d,where_,def_,body⟩ := body_issued f.dtor.found
  exact ⟨⟨p,occurs member,decl⟩,⟨d,where_,occurs def_,body⟩⟩

def dispose (output : Result Vive.C.Export) (header : String) (observe : Bool) (alias sym : String)
    (payload : Payload) (book : Vive.C.Mapped.Owners.Ledger) := do
  let e ← output.toOption
  let api ← Vive.C.Mapped.Owners.Runtime.Parser.library observe header
  let plan ← (Vive.C.Resources.read e.unit.declarations).plan alias sym
  plan.execute api.link payload book

theorem File.disposes (rt : Vive.C.Mapped.Owners.Runtime.Checked observe header)
    (rep : Represents f.dtor.checked.shape x value) (prior : Paired book m) :
    dispose (req.emit f.source root) header observe (f.entry.lowering.layout.ctype ty)
        (f.entry.lowering.layout.dropName ty) x book = some (x.cleared,applied book x.trace) ∧
      Paired (applied book x.trace) (Reference.release value m) := by
  have seen : (req.emit f.source root).toOption = some f.product := congrArg Except.toOption f.issued
  unfold dispose
  rw [seen,rt.read]
  exact linked rt f.dtor.checked rep prior

end ViveProofs.ABI.Resources
