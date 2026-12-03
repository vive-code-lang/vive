-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Clauses
import ViveProofs.Inference.Discovery.Watching.Initial

/-! A visited clause has supplied its equation or registered a
    dependency on an unresolved receiver. Accumulating more
    equations preserves this obligation. At an empty queue the
    surviving assignments satisfy every visited clause. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Watching (typeAt type_iff PendingAt Scheduled start)

def Clause.done (f : Forest) (w : Agenda) (job : Nat) : Clause → Prop
  | .fact p => Implies (Fits f.nodes) p
  | .read i p => PendingAt f w i job ∨ ∃ t, typeAt f i = some t ∧ Implies (Fits f.nodes) (p t)

def Done (f : Forest) (w : Agenda) (job : Nat) (cs : Clauses) := ∀ c ∈ cs, c.done f w job

theorem done_append : Done f w j (xs ++ ys) ↔ Done f w j xs ∧ Done f w j ys := List.forall_mem_append

theorem Done.later (g : Growth q z) (active : Scheduled q.pending.queue) (size : n ≤ width q)
    (scope : Scoped n cs) (ready : Done q.forest q.pending.queue job cs) :
    Done z.forest z.pending.queue job cs := by
  intro c mem
  have first := ready c mem
  have shape := scope c mem
  cases c with
  | fact p => exact fun σ fit => first σ (g.retains σ fit)
  | read v p =>
    rcases first with waiting | ⟨t,found,has⟩
    · exact .inl (g.tracking.pending active (Nat.lt_of_lt_of_le shape.1 size) waiting)
    · exact .inr ⟨t,Watching.known_later g.retains found,fun σ fit => has σ (g.retains σ fit)⟩

theorem Done.pop {ctx : Data} (done_ : Done ctx.forest w job cs) (next : w.todo = i :: rest) (other : job ≠ i) :
    let q := start ctx w i rest next
    Done q.forest q.pending.queue job cs := by
  dsimp only
  intro c mem
  have ready := done_ c mem
  cases c with
  | fact p => exact ready
  | read v p =>
    rcases ready with seen|fixed
    · exact .inl (seen.pop next other)
    · exact .inr fixed

theorem Done.holds (done_ : Done f w job cs) (absent : job ∉ w.todo) : Holds (Fits f.nodes) cs := by
  intro c seen
  have ready := done_ c seen
  cases c with
  | fact p => exact ready
  | read v p =>
    intro ty forced
    have found := (type_iff ..).mpr forced
    rcases ready with waiting|⟨_,known_,ensures⟩
    · rw [waiting.unresolved absent] at found
      cases found
    · cases Option.some.inj (known_.symm.trans found)
      exact ensures

def Accounted (ds : Array Decl) (rules : Rules) (f : Forest) (work : Agenda) :=
  ∀ i (h : i < ds.size), i ∈ work.todo ∨ Done f work i (rules ds[i])

theorem Accounted.initial (ds : Array Decl) (f : Forest) (rs : Rules) :
    Accounted ds rs f (PrivateInputs.initial f ds.size) := fun _ b => .inl (List.mem_range.mpr b)

theorem Accounted.finished (all : Accounted ds rules f w) (empty : w.todo = []) : Satisfies (Fits f.nodes) ds rules := by
  intro d mem
  obtain ⟨i,b,rfl⟩ := Array.getElem_of_mem mem
  have absent : i ∉ w.todo := by simp [empty]
  exact ((all i b).resolve_left absent).holds absent

end ViveProofs.Inference.Discovery.Conditional
