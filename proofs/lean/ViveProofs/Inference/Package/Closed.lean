-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Header

/-! Decompose collection in an isolated scheme unit. Its lexical
    validation can use the declared binder and intrinsic operations.
    The required payload must have an empty procedure reference list. -/

namespace ViveProofs.Inference.Package

open Vive.Surface Vive.Surface.Elaboration

open Templates (plan Table Visible)
open Templates.Lexical (Public References)
open Elaboration.Templates (Definitions definitions collect calls)

def scope (d : Decl) := Std.HashSet.ofList [d.name.text]
def localFns (d : Decl) (fn : FunctionDecl) := ({} : Definitions).insert d.name.text fn
def sole (path : String) (d : Decl) (fn : FunctionDecl) (b : Token) :=
  ({} : Table).insert d.name.text (plan {} path d fn b)

def SelfContained (path : String) (d : Decl) (fn : FunctionDecl) (b : Token) :=
  let t := plan {} path d fn b
  Public {} (localFns d fn) t ∧ References {} (localFns d fn).contains t #[]

theorem same_names (path : String) (d : Decl) (fn : FunctionDecl) (b : Token) :
    (sole path d fn b).contains = (localFns d fn).contains := by
  funext name
  simp [sole,localFns,Std.HashMap.contains_insert]

theorem sole_entry (path : String) (d : Decl) (fn : FunctionDecl) (b : Token) :
    (sole path d fn b).get! d.name.text = plan {} path d fn b := by
  simp [sole,Std.HashMap.get!_eq_getElem!]

theorem scope_self (d : Decl) : d.name.text ∈ scope d := by
  rw [Std.HashSet.mem_iff_contains,scope,Std.HashSet.contains_ofList]
  simp

theorem Contract.legal (c : Contract d fn b) (one : src.declarations = #[d]) (path : String) :
    Templates.LegalGroup #[(path,src)] {} (scope d) := by
  unfold Templates.LegalGroup Templates.LegalUnit Templates.Legal
  simp only [Array.mem_singleton,forall_eq,one,c.candidate,Option.some.injEq,Prod.mk.injEq]
  rintro g r ⟨rfl,rfl⟩
  exact c.valid _

theorem Contract.locals (c : Contract d fn b) (one : src.declarations = #[d]) (path : String) :
    definitions #[(path,src)] = localFns d fn := by simp [definitions,one,c.1,localFns]

theorem Contract.collect (c : Contract d fn b) (one : src.declarations = #[d]) (path : String) {ts : Table} :
    (collect #[(path,src)] {} (scope d) = .ok ts ∧ calls {} (ts.get! d.name.text) ts.contains = .ok #[]) ↔
      SelfContained path d fn b ∧ ts = sole path d fn b := by
  let t := plan {} path d fn b
  let table := sole path d fn b
  let defs := localFns d fn
  have entry : t.decl.name.text ∈ scope d := scope_self d
  have hit : table[d.name.text]? = some t := by simp [table,sole,t]
  have tbl : Templates.schemes {} #[(path,src)] = table := c.table one path
  rw [Templates.Lexical.collect_iff, Templates.Lexical.WellFormed, tbl, c.locals one path]
  rw [and_iff_right (c.legal one path)]
  constructor
  · rintro ⟨⟨valid,rfl⟩,read⟩
    rw [sole_entry,Templates.Lexical.calls_iff,same_names] at read
    exact ⟨⟨(valid _ _ hit).1 entry,read⟩,rfl⟩
  · rintro ⟨⟨public_,refs⟩,rfl⟩
    refine ⟨⟨?_,rfl⟩,?_⟩
    · intro n scheme h
      simp only [table,sole,Std.HashMap.getElem?_insert,Std.HashMap.getElem?_empty] at h
      split at h <;> cases h
      exact ⟨fun _ => public_,#[],refs,by simp⟩
    · rw [sole_entry,Templates.Lexical.calls_iff,same_names]
      exact refs

end ViveProofs.Inference.Package
