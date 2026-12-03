-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Statements

namespace ViveProofs.Scheduling.Scope
open Vive.Surface Vive.Surface.Concurrency

def Binding : Stmt → Prop
  | .bind .. => True
  | _ => False

private theorem Launch.binding (h : Launch group st w) : Binding st := by cases h; trivial

private theorem Parsed.binding {i : Nat} (h : Parsed group body plan) (bound : i < plan.workers.size)
    (hit : body[i]? = some st) : Binding st := by
  by_cases child : i < plan.children.size
  · have at_ : plan.children[i]? = some plan.children[i] := Array.getElem?_eq_getElem child
    obtain ⟨_,source,spawn⟩ := h.origin at_
    cases Option.some.inj (hit.symm.trans source)
    exact spawn.binding
  · cases front : plan.foreground with
    | none => simp [Concurrency.Scope.workers,front,Option.toArray,child] at bound
    | some w =>
      have eq : i = plan.children.size := by
        simp [Concurrency.Scope.workers,front,Option.toArray] at bound
        omega
      subst i
      obtain ⟨_,source,worker⟩ := h.foreground front
      cases Option.some.inj (hit.symm.trans source)
      cases worker
      trivial

/-- All non-binding statements survive the split into launches,
    foreground and continuation, including nested task scopes. -/
theorem Parsed.suffix (h : Parsed group body plan) (mem : st ∈ body) (notBind : ¬Binding st) : st ∈ plan.tail := by
  obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp mem
  have lo : plan.workers.size ≤ i := by
    apply Nat.le_of_not_gt
    exact fun early => notBind (h.binding early (by simp [hi,eq]))
  rw [h.tail,Array.mem_extract_iff_getElem]
  exact ⟨i-plan.workers.size,by simp; omega,by simpa [Nat.add_sub_of_le lo] using eq⟩

open Vive.Surface.Elaboration ViveProofs.Parser
open Effects.Generation (subblocks)

/-- One actual scope at any sibling position or lexical depth. The
    descent also enters the body of an enclosing task scope. -/
inductive Encloses (group : Token) (body : Array Stmt) : Stmt → Prop where
  | here : Encloses group body (.taskScope group body)
  | under (sub : xs ∈ subblocks st) (hit : child ∈ xs) (next : Encloses group body child) : Encloses group body st
  | task (hit : child ∈ nestedBody) (next : Encloses group body child) : Encloses group body (.taskScope outer nestedBody)

def Within (xs : Array Stmt) (group : Token) (body : Array Stmt) := ∃ st ∈ xs, Encloses group body st

private theorem Encloses.statement (h : Encloses group body st) : ¬ Binding st := by
  cases h with
  | here | task => simp [Binding]
  | under sub _ _ => cases st <;> simp_all [subblocks,Binding]

def Admitted (group : Token) (body : Array Stmt) := ∃ s flag t, Closed group body (fun xs => statements xs) s flag t

theorem CheckedStatement.admitted (ok : CheckedStatement (.taskScope group body)) : Admitted group body := by
  obtain ⟨_,_,_,_,ran⟩ := ok
  exact ⟨_,_,_,statement_closed ran⟩

theorem Encloses.admitted (h : Encloses group body st) (checked : CheckedStatement st) : Admitted group body := by
  induction h with
  | here => exact checked.admitted
  | under sub hit _ ih => exact ih ((checked.subblock sub).statement hit)
  | task hit next ih =>
    obtain ⟨s,flag,t,admitted⟩ := checked.admitted
    obtain ⟨plan,_,_,_,parsed,_,_,tail,_⟩ := admitted.inferred
    have entered : CheckedBlock plan.tail := ⟨_,_,_,_,tail⟩
    exact ih (entered.statement (parsed.suffix hit next.statement))

theorem Within.admitted (h : Within xs group body) (checked : CheckedBlock xs) : Admitted group body := by
  obtain ⟨st,hit,encloses⟩ := h
  exact encloses.admitted (checked.statement hit)

end ViveProofs.Scheduling.Scope
