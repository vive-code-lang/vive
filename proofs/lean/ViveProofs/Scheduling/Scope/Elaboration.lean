-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Admission
import ViveProofs.Scheduling.Scope.Observation
import Vive.Surface.Elaboration.Statements

namespace ViveProofs.Scheduling.Scope
open Vive.Surface Vive.Surface.Concurrency

open Vive.Surface.Elaboration ViveProofs.Parser

/-- Inference for the children visits each launch in lexical order.
    It binds an observation and uses that payload variable as the
    expected type of the direct worker call. -/
inductive Acquired : List Worker → Problem → Problem → Prop where
  | nil : Acquired [] s s
  | child (binding : Reads (bindObservation w.name) s payload u)
      (call : Reads (Elaboration.expression w.call (some payload)) u actual v)
      (rest : Acquired ws v t) : Acquired (w :: ws) s t

def acquire (w : Worker) (_ : Unit) : Solve (ForInStep Unit) := do
  let payload ← bindObservation w.name
  discard <| Elaboration.expression w.call (some payload)
  return .yield ()

theorem acquired {ws : Array Worker} {x : Unit} (ok : Reads (forIn ws () acquire) s x t) :
    Acquired ws.toList s t := by
  rw [← Array.forIn_toList] at ok
  generalize ws.toList = children at *
  induction children generalizing s with
  | nil =>
    rw [List.forIn_nil,reads_pure] at ok
    exact ok.2 ▸ .nil
  | cons first tail ih =>
    rw [List.forIn_cons,reads_bind] at ok
    obtain ⟨step,after,one,rest⟩ := ok
    simp [acquire,and_assoc] at one
    obtain ⟨payload,u,bound,⟨value,called⟩,rfl⟩ := one
    exact .child bound called (ih rest)

theorem Acquired.origin (h : Acquired ws s t) (hit : w ∈ ws) :
    ∃ start payload u v actual, Reads (bindObservation w.name) start payload u ∧
      Reads (Elaboration.expression w.call (some payload)) u actual v := by
  induction h with
  | nil => cases hit
  | child bind call _ ih =>
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨_,_,_,_,_,bind,call⟩
    · exact ih hit

/-- The foreground is an ordinary lexical binding. -/
inductive Prepared : Option Worker → Problem → Problem → Prop where
  | idle : Prepared none s s
  | call (context : Reads (expected? w.annotation) s desired u)
      (value : Reads (Elaboration.expression w.call desired) u actual v)
      (bound : Reads (Elaboration.bind w.name actual) v () t) : Prepared (some w) s t

def enter (s : Problem) := {s with task := true,taskDepth := s.inside,scope := {}}
def leave (s end_ : Problem) := {end_ with locals := s.locals,scope := s.scope,taskDepth := s.taskDepth}

@[simp] private theorem lifted {s t : Problem} (x : Except String α) :
    Reads (liftM x) s v t ↔ x = .ok v ∧ s = t := by
  cases x with
  | error _ => constructor <;> intro h <;> first | cases h.1 | cases h
  | ok a => rw [Except.ok.injEq]; exact reads_pure a

/-- An accepted scoped statement has an eligible parent result. All
    outer obligations are settled on entry and all local obligations
    are settled on exit. Exiting restores lexical bindings, names
    and the ambient task depth. -/
structure Closed (group : Token) (body : Array Stmt) (visit : Array Stmt → Solve Bool)
    (s : Problem) (terminal : Bool) (t : Problem) : Prop where
  before : s.pending.isEmpty
  parent : parentResult s.env s.result
  inferred : ∃ plan a b final, Parsed group body plan ∧ Acquired plan.children.toList (enter s) a ∧
    Prepared plan.foreground a b ∧ Reads (visit plan.tail) b terminal final ∧
      final.pending.isEmpty ∧ t = leave s final

variable {visit : Array Stmt → Solve Bool}

theorem statement_closed (ok : Reads (Elaboration.statement (.taskScope group body) capturing (fun xs _ => visit xs)) s v t) :
    Closed group body visit s v t := by
  simp [Elaboration.statement,reads_ite,read_iff,nested,and_assoc,-Bool.exists_bool] at ok
  obtain ⟨before,parent,plan,admitted,_,_,mid,workers,_,last,done,rfl,rfl⟩ := ok
  have children : Acquired plan.children.toList (enter s) mid := acquired workers
  refine ⟨before,parent,?_⟩
  cases foreground : plan.foreground with
  | none =>
    simp [foreground,and_assoc,-Bool.exists_bool] at done
    obtain ⟨_,_,ran,settled,rfl,rfl⟩ := done
    exact ⟨plan,mid,mid,_,admitted,children,foreground.symm ▸ .idle,ran,settled,rfl⟩
  | some w =>
    simp [foreground,and_assoc,-Bool.exists_bool] at done
    obtain ⟨_,_,context,_,_,payload,_,_,bound,_,_,ran,settled,rfl,rfl⟩ := done
    exact ⟨plan,mid,_,_,admitted,children,foreground.symm ▸ .call context payload bound,ran,settled,rfl⟩

theorem Closed.restored (h : Closed group body visit s flag t) :
    t.pending.isEmpty ∧ t.locals = s.locals ∧ t.scope = s.scope ∧ t.taskDepth = s.taskDepth := by
  obtain ⟨_,_,_,_,_,_,_,_,settled,rfl⟩ := h.inferred
  exact ⟨settled,rfl,rfl,rfl⟩

end ViveProofs.Scheduling.Scope
