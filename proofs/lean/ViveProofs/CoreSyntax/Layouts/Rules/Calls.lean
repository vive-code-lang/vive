-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Rules.Arguments
import ViveProofs.CoreSyntax.Layouts.Binding
import ViveProofs.CoreSyntax.Call.Actuals
import ViveProofs.CoreSyntax.Call.Binding

/-! Cross-procedure equalities in physical type inference. The target
    is selected in the caller's scope. Each edge pairs an actual formal
    at its corresponding callee position. The second branch of a fork
    receives the complement of the first branch's explicit operands. -/
namespace ViveProofs.CoreSyntax.Layouts.Rules
open Vive.Frontend.Layouts
open Vive.Source (Module Procedure Formal)

def complement (names : List String) (first : Vive.Source.Call) : Vive.Source.Call :=
  ⟨some (names.filter (!(first.operands.getD []).contains ·)),[]⟩

def Request (names : List String) (target : String) (binding : Vive.Source.Call) : List String → Prop
  | "fork" :: left :: right :: xs => ∃ first, Call.Binding (Vive.Source.Call.given xs) first ∧
    ((target = left ∧ binding = first) ∨ (target = right ∧ binding = complement names first))
  | op :: name :: xs => DirectCall op ∧ target = name ∧ Call.Forwarding.Binding xs binding
  | _ => False

theorem request_iff : (t,b) ∈ (c : Caller).calls args ↔ Request c.formals t b args := by
  unfold Caller.calls
  split
  · simp [Request,←Call.parse_iff,Vive.Source.Call.remaining,Vive.Analysis.withMembers,complement,eq_comm]
  · rename_i op name xs absent
    rw [Request.eq_2 _ _ _ _ _ _ absent,←directCall_iff]
    cases read : Vive.Source.Call.parseInputs xs <;> by_cases cond : Vive.Source.Call.direct op <;>
      simp [cond,←Call.Forwarding.binding_iff,read,eq_comm]
  · rw [Request.eq_3] <;> simp_all

theorem direct (h : DirectCall op) (c : Caller) (binding : Call.Forwarding.Binding xs b) :
    c.calls (op :: t :: xs) = [(t,b)] := by
  have no : op ≠ "fork" := by
    rintro rfl
    rcases h with a | ⟨_,eq⟩
    · simp at a
    · cases eq
  rw [Caller.calls.eq_2 _ _ _ _ (by simp [no]),if_pos (directCall_iff.mpr h),Call.Forwarding.binding_iff.mpr binding]

def Actual (names : List String) (b : Vive.Source.Call) (arity i : Nat) (x : String) :=
  (∃ xs, b.operands = some xs ∧ xs[i]? = some x) ∨ (b.operands = none ∧ i < arity ∧ names[i]? = some x)

private theorem actual_iff (input : (ys : List Formal)[i]? = some y) :
    ((b : Vive.Source.Call).operands.getD names)[i]? = some x ↔ Actual names b ys.length i x := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp input
  unfold Actual
  cases b.operands <;> simp [lt]

def Binding (r : Row) (b : Vive.Source.Call) (callee : Site) (p : Procedure) (pair : Pair) :=
  ∃ (i : Nat) (x : String) (f : Formal), Actual r.names b p.frame.formals.length i x ∧ p.frame.formals[i]? = some f ∧
    x ∈ r.names ∧ pair = ((r.site,x),(callee,f.name))

private theorem zipped {xs : List String} {ys : List Formal} :
    (x,y) ∈ xs.zip ys ↔ ∃ i : Nat, xs[i]? = some x ∧ ys[i]? = some y := by
  constructor
  · intro mem
    obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨i,List.getElem?_zip_eq_some.mp e⟩
  · rintro ⟨i,inputs⟩
    exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr inputs)

private theorem positions (r : Row) (b : Vive.Source.Call) (p : Procedure) :
    (let ys := p.frame.formals
     let xs := b.operands.getD r.names
     pair ∈ (xs.zip ys).filterMap fun (x,f) => if r.names.contains x then some ((r.site,x),(callee,f.name)) else none) ↔
      Binding r b callee p pair := by
  constructor
  · intro mem
    obtain ⟨⟨x,f⟩,both,put⟩ := List.mem_filterMap.mp mem
    obtain ⟨i,act,input⟩ := zipped.mp both
    dsimp only at put
    split at put
    · rename_i formal
      exact ⟨i,x,f,(actual_iff input).mp act,input,List.contains_iff_mem.mp formal,(Option.some.inj put).symm⟩
    · cases put
  · rintro ⟨i,x,f,act,input,formal,rfl⟩
    exact List.mem_filterMap.mpr ⟨(x,f),zipped.mpr ⟨i,(actual_iff input).mpr act,input⟩,if_pos (List.contains_iff_mem.mpr formal)⟩

def Across (ms : List Module) (r : Row) (target : String) (b : Vive.Source.Call) (edge : Pair) :=
  ∃ callee p, Index.Selected ms r.file target callee p ∧ Binding r b callee p edge

theorem endpoints_iff : pair ∈ ((r : Row).caller (catalog ms)).endpoints (t,b) ↔ Across ms r t b pair := by
  simp only [Caller.endpoints,Row.place,Row.index,Row.formals,Across,Index.selected_iff]
  change (pair ∈ match (catalog ms).target? r.file t with | none => [] | some callee => _) ↔ _
  cases hit : (catalog ms).target? r.file t with
  | none => simp
  | some site =>
    constructor
    · intro yes; exact ⟨site,_,⟨rfl,rfl⟩,(positions r b _).mp yes⟩
    · rintro ⟨_,_,⟨eq,rfl⟩,bind⟩
      cases Option.some.inj eq
      exact (positions r b _).mpr bind

def Invoked (ms : List Module) (r : Row) (args : List String) (pair : Pair) :=
  ∃ t b, Request r.names t b args ∧ Across ms r t b pair

def Moved (r : Row) (args : List String) (pair : Pair) :=
  ∃ x y, args = ["move",x,y] ∧ x ∈ r.names ∧ y ∈ r.names ∧ pair = ((r.site,x),(r.site,y))

def Relates (ms : List Module) (r : Row) (args : List String) (pair : Pair) :=
  Moved r args pair ∨ Invoked ms r args pair

private theorem callers : pair ∈ (((r : Row).caller (catalog ms)).calls args).flatMap ((r.caller (catalog ms)).endpoints) ↔
    Invoked ms r args pair := by
  simp only [List.mem_flatMap,Prod.exists,request_iff,Row.formals,endpoints_iff,Invoked]

theorem pairs_iff : pair ∈ facts ms Row.pairs ↔ Occurs ms (Relates ms) pair := by
  apply occurs_iff
  intro r args read
  simp only [Row.pairs,read,Caller.pairs,Row.place,Row.declared,Relates,Moved]
  split
  · rename_i x y
    split <;> simp only [List.mem_cons,List.mem_reverse,callers] <;> simp_all [and_assoc]
  · simp only [List.mem_reverse,callers]; simp_all

def Neighbor (ms : List Module) (x y : SlotId) :=
  Occurs ms (Relates ms) (x,y) ∨ Occurs ms (Relates ms) (y,x)

theorem neighbor_iff : Edge (constraints ms).graph.adjacent x y ↔ Neighbor ms x y := by
  simp only [adjacent_iff,Paired,pairs_iff,Neighbor]

end ViveProofs.CoreSyntax.Layouts.Rules
