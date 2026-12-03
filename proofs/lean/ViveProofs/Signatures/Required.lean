-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Signature
import Vive.Core.Result

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

open Vive.Core.Result (bind_ok)

def Single (u : ParsedModule) (d : Decl) : Prop :=
  u.imports = #[] ∧ u.declarations = #[d] ∧ d.isPublic ∧
  ∃ fn binder, d.value = .function fn ∧ fn.typeParameters = #[binder]

private theorem when_true {b : Bool} {v y : α} {msg : String}
    (h : (if b then .ok v else .error msg) = Except.ok y) : b = true ∧ v = y := by
  cases b <;> simp_all

theorem single (pass : schemeHeader path u = .ok d) : Single u d := by
  by_cases empty : u.imports.isEmpty = false
  · simp [schemeHeader, empty] at pass
    contradiction
  have emptyTrue : u.imports.isEmpty := by simpa using empty
  simp only [schemeHeader, emptyTrue, ↓reduceIte, pure_bind] at pass
  split at pass <;> try contradiction
  rename_i decl only
  split at pass <;> try contradiction
  rename_i fn value
  split at pass <;> try contradiction
  rename_i binder params
  obtain ⟨ok,rfl⟩ := when_true pass
  simp only [Bool.and_eq_true] at ok
  exact ⟨by simpa using emptyTrue, Array.toList_inj.mp only, ok.1.1.1.1.1,
    fn,binder,value,Array.toList_inj.mp params⟩

theorem source_checked (h : sourceScheme path doc unit d = .ok payload) :
    payload.unit = {unit with imports := #[], declarations := #[d]} ∧
    Elaboration.checkScheme path payload.unit d = .ok payload.requirements := by
  unfold sourceScheme at h
  obtain ⟨_,_,h⟩ := bind_ok h
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  simp only [pure_bind] at h
  obtain ⟨rules,checked,eq⟩ := bind_ok h
  cases eq
  exact ⟨rfl,checked⟩

def update (m : Interface) (d : Decl) (payload : SourceScheme) : Interface :=
  let base := m.noteProcedure d.name.text m.path d.name.toSite false
  {base with schemes := base.schemes.insert d.name.text payload}

private theorem collected (shape : Single unit d) (pass : m.collect unit m.path true text = .ok out) :
    unit.name.text = m.name ∧ (d.name.text ∉ m.schemes ∧ d.name.text ∉ m.members) ∧ ∃ payload,
      sourceScheme m.path (Authoring.Document.ofString text) unit d = .ok payload ∧
      out = update m d payload := by
  obtain ⟨imports,decls,pub,fn,binder,kind,params⟩ := shape
  by_cases diff : unit.name.text ≠ m.name
  · simp [Interface.collect, diff] at pass
    contradiction
  have same : unit.name.text = m.name := by simpa using diff
  simp [Interface.collect, Interface.collectDeclaration, same, imports, decls, pub, kind, params] at pass
  split at pass <;> try contradiction
  split at pass <;> try contradiction
  rename_i fresh
  cases mk : sourceScheme m.path (Authoring.Document.ofString text) unit d with
  | error msg => rw [mk] at pass; contradiction
  | ok payload =>
    rw [mk] at pass
    refine ⟨same, ?_, payload, rfl, (Except.ok.inj pass).symm⟩
    simp [Interface.noteProcedure, Std.HashMap.mem_iff_contains] at fresh ⊢
    exact fresh.1.1.1

/-- A recovered required definition keeps the actual parsed module and the
    requirements obtained by checking its sole numeric declaration. -/
structure Definition (path moduleName originName : String) (row : Json) (d : Decl) (payload : SourceScheme) : Prop where
  origin : row.getObjValAs? String "origin" = .ok originName
  name : row.getObjValAs? String "name" = .ok d.name.text
  parsed : ∃ text, row.getObjValAs? String "source" = .ok text ∧ parseModule path text = .ok payload.unit
  owner : payload.unit.name.text = moduleName
  header : schemeHeader path payload.unit = .ok d
  checked : Elaboration.checkScheme path payload.unit d = .ok payload.requirements

theorem required (pass : Interface.readRequired m row = .ok out) : ∃ d payload,
    (d.name.text ∉ m.schemes ∧ d.name.text ∉ m.members) ∧ Definition m.path m.name m.origin row d payload ∧ out = update m d payload := by
  unfold Interface.readRequired at pass
  obtain ⟨origin,ho,h⟩ := bind_ok pass
  by_cases mismatch : origin ≠ m.origin
  · simp [mismatch] at h; contradiction
  have eq : origin = m.origin := by simpa using mismatch
  subst origin
  simp only [beq_self_eq_true, ↓reduceIte, pure_bind] at h
  obtain ⟨text,ht,h⟩ := bind_ok h
  obtain ⟨unit,parse,h⟩ := bind_ok h
  obtain ⟨d,hd,h⟩ := bind_ok h
  obtain ⟨name,hn,h⟩ := bind_ok h
  by_cases wrong : d.name.text ≠ name
  · simp [wrong] at h; contradiction
  have eq : d.name.text = name := by simpa using wrong
  subst name
  simp only [beq_self_eq_true, ↓reduceIte, pure_bind] at h
  have shape := single hd
  obtain ⟨owner,fresh,payload,make,update⟩ := collected shape h
  obtain ⟨isolated, checked⟩ := source_checked make
  have same : payload.unit = unit := by
    rw [isolated, ← shape.1, ← shape.2.1]
  rw [← same] at parse owner hd
  exact ⟨d,payload,fresh,⟨ho,hn,⟨text,ht,parse⟩,owner,hd,checked⟩,update⟩

def Validated (m : Interface) (row : Json) : Prop :=
  ∃ d payload, Definition m.path m.name m.origin row d payload ∧ m.schemes[d.name.text]? = some payload

theorem readRequired_valid (ok : Interface.readRequired m row = .ok out) : Validated out row := by
  obtain ⟨d,p,fresh,defn,rfl⟩ := required ok
  exact ⟨d,p,defn,by simp [update]⟩

theorem readRequired_keeps (ok : Interface.readRequired m row = .ok out) (earlier : Validated m old) :
    Validated out old := by
  obtain ⟨d,p,fresh,defn,rfl⟩ := required ok
  obtain ⟨c,u,prev,hc⟩ := earlier
  have ne : d.name.text ≠ c.name.text := by
    intro eq
    rw [eq] at fresh
    rw [Std.HashMap.getElem?_eq_none fresh.1] at hc
    contradiction
  refine ⟨c,u,prev,?_⟩
  simpa [update, Interface.noteProcedure, Std.HashMap.getElem?_insert, ne] using hc

theorem readFinalizer_keeps (ok : Interface.readFinalizer m row = .ok out) (earlier : Validated m old) :
    Validated out old := by
  unfold Interface.readFinalizer at ok
  obtain ⟨routine,_,ok⟩ := bind_ok ok
  obtain ⟨next,insert,done⟩ := bind_ok ok
  unfold Interface.insertMember at insert
  split at insert
  · contradiction
  cases insert; cases done
  exact earlier

end ViveProofs.Signatures
