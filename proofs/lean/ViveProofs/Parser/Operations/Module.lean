-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations
import ViveProofs.Parser.Operations.Plan

/-! An authored operation crosses two compiler stages. The value
    module retains its token slice, then the standalone operation
    checker selects, parses and elaborates that exact slice. -/
namespace ViveProofs.Parser.Operations
open Vive.Surface (Token Decl FunctionDecl ParsedModule)
open Vive.Surface.Operations (selected? parse elaborate project checkModule)

def Retains (d : Decl) (tokens : Array Token) :=
  ∃ fn, d.value = .function fn ∧ fn.body = .operation tokens

theorem Retains.select (op : Retains d ts) (member : d ∈ m.declarations) : (selected? m).isSome := by
  rw [selected?,Array.find?_isSome]
  obtain ⟨fn,eq,body⟩ := op
  exact ⟨d,member,by simp [eq,body]⟩

private abbrev Found := MProd (Option Token) (Std.HashMap String Parsed)
private def inspect (path : String) (d : Decl) (r : Found) : Except String (ForInStep Found) := do
  if let .function {body := .operation tokens,..} := d.value then
    let op ← parse path tokens
    return .yield ⟨r.fst.orElse fun _ => some d.name,r.snd.insert d.name.text op⟩
  return .yield r

private theorem absent (h : forIn (ds : List Decl) init (inspect path) = .ok t) (empty : t.fst = none) :
    init.fst = none ∧ ∀ d ∈ ds, ∀ ts, ¬Retains d ts := by
  induction ds generalizing init with
  | nil => simpa [pure,Except.pure] using ((congrArg MProd.fst (Except.ok.inj h)).trans empty)
  | cons d ds ih =>
    rw [List.forIn_cons] at h
    obtain ⟨v,head,tail⟩ := ok_bind h
    unfold inspect at head
    split at head
    · obtain ⟨_,_,e⟩ := ok_bind head
      cases e
      have := (ih tail).1
      cases e : init.fst <;> simp [e,Option.orElse] at this
    · rename_i no
      cases head
      obtain ⟨none_,others⟩ := ih tail
      refine ⟨none_,List.forall_mem_cons.mpr ⟨?_,others⟩⟩
      rintro ts ⟨fn,eq,body⟩
      cases fn
      cases body
      apply no
      exact eq

theorem Retains.standalone (op : Retains d ts) (member : d ∈ m.declarations)
    (checked : checkModule path m catalog options = .ok units) : m.declarations = #[d] := by
  unfold checkModule at checked
  obtain ⟨_,select⟩ := Option.isSome_iff_exists.mp (op.select member)
  simp only [select] at checked
  obtain ⟨⟨body,table⟩,scan,pass⟩ := ok_bind checked
  change forIn m.declarations (⟨none,∅⟩ : Found) (inspect path) = .ok ⟨body,table⟩ at scan
  rw [←Array.forIn_toList] at scan
  have found : body.isSome := by
    cases body
    · exact ((absent scan rfl).2 d (Array.mem_toList.mpr member) ts op).elim
    · rfl
  by_cases singleton : m.declarations.size = 1
  · obtain ⟨x,one⟩ := Array.size_eq_one_iff.mp singleton
    simp [one] at member
    simpa [member] using one
  · simp [found,singleton] at pass
    cases pass

theorem Retains.checked (op : Retains d ts) (member : d ∈ m.declarations)
    (checked : checkModule path m catalog options = .ok units) :
    ∃ p product table, catalog = some table ∧ parse path ts = .ok p ∧
      elaborate path p (project table) table.procedures.contains = .ok product := by
  have singleton := op.standalone member checked
  obtain ⟨_,select⟩ := Option.isSome_iff_exists.mp (op.select member)
  unfold checkModule at checked
  simp only [select,singleton,←Array.forIn_toList] at checked
  obtain ⟨⟨_,_,_,_,_,_,_⟩,eq,body⟩ := op
  cases body
  simp only [List.forIn_cons, List.forIn_nil, eq, pure_bind, bind_pure, bind_assoc] at checked
  obtain ⟨p,read,pass⟩ := ok_bind checked
  by_cases public_ : d.isPublic
  · simp [public_,Option.orElse] at pass
    cases pass
  by_cases imports : m.imports.isEmpty
  · simp [public_,imports,Option.orElse,Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_insert_self] at pass
    cases catalog with
    | none => cases pass
    | some table =>
      obtain ⟨unit,lower,_⟩ := ok_bind pass
      exact ⟨p,unit,table,rfl,read,lower⟩
  · simp [public_,imports,Option.orElse] at pass
    cases pass

/-- Every retained declaration in this module has a valid plan on its
    originally selected source tokens. -/
def ValidatedAt (path : String) (d : Decl) :=
  ∀ ts, Retains d ts → ∃ op, Captured path ts op ∧ ValidDeclaration op

def Validated (path : String) (m : ParsedModule) := ∀ d ∈ m.declarations, ValidatedAt path d

theorem validated (checked : checkModule path m catalog options = .ok units) : Validated path m := by
  intro d mem ts op
  obtain ⟨_,_,_,_,read,accepted⟩ := op.checked mem checked
  exact ⟨_,parse_iff.mp read,elaborate_valid accepted⟩

theorem import_excludes (checked : Vive.Surface.Operations.checkImport path m = .ok unit) : ¬(selected? m).isSome := by
  intro used
  unfold Vive.Surface.Operations.checkImport at checked
  simp only [used,↓reduceIte,pure_bind] at checked
  obtain ⟨_,_,fail⟩ := ok_bind checked
  cases fail

theorem validated_import (checked : Vive.Surface.Operations.checkImport path m = .ok unit) : Validated path m := by
  intro d mem ts op
  exact (import_excludes checked (op.select mem)).elim

end ViveProofs.Parser.Operations
