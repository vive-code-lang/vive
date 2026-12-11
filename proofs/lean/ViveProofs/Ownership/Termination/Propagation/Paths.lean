-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Returned
import ViveProofs.Ownership.Termination.Propagation.Effects
import ViveProofs.Ownership.Termination.Propagation.Frames

/-!
# Finite paths through the projected frames

A summary excludes infinite executions and describes
each normal exit. A checked branch covers every possible
turn and excludes divergence in any called procedure.
Joining the summaries of its successors supplies both
properties at the current site.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

variable {q : CheckedProc} {g : Checked} {s : Store}

def Concludes (g : Checked) (q : CheckedProc) (pc : Nat) (s : Store) (xs : Options Bool) :=
  ∀ {t}, Fits s t → Stops g q pc t ∧ ∀ {b out}, Leaves g q b out pc t → Outcome xs b out

theorem Concludes.more (ok : Concludes g q pc s xs) (h : ∀ x ∈ xs, x ∈ ys) : Concludes g q pc s ys := by
  intro t fit
  refine ⟨(ok fit).1,?_⟩
  intro b out run
  obtain ⟨u,hit,matching⟩ := (ok fit).2 run
  exact ⟨u,h _ hit,matching⟩

structure Summary (g : Checked) (q : CheckedProc) (pc : Nat) (s : Store) where
  replies : Options Bool
  ok : Concludes g q pc s replies

structure Invocation (g : Checked) (name : String) (s : Store) where
  replies : Options Bool
  quiet : ∀ {t}, Fits s t → QuietAt g name t
  answers : ∀ {t b out}, Fits s t → Answered g name t b out → Outcome replies b out

def Summary.worker (result : Summary g q 0 (initial q s)) (hit : Machine.findProc g name = .ok q)
    (local_ : q.decl.nativeLeaf = none) : Invocation g name s :=
  ⟨result.replies,by
    intro t fit σ policy oracle mem host
    rintro ⟨w,found,_,inf⟩
    cases Except.ok.inj (found.symm.trans hit)
    exact (result.ok (fit.initial q)).1 _ _ _ _ inf,by
    intro t b out fit response
    cases response with
    | native found native => cases Except.ok.inj (found.symm.trans hit); rw [local_] at native; contradiction
    | worker found _ run =>
      cases Except.ok.inj (found.symm.trans hit)
      exact (result.ok (fit.initial q)).2 (leaves run)⟩

structure Branch (g : Checked) (q : CheckedProc) (pc : Nat) (s : Store) where
  moves : Options Nat
  continues : ∀ b, q.code[pc]? ≠ some (.ret b)
  calls : ∀ {t}, Fits s t → ChildrenAt g q pc t
  step : ∀ {t k out}, Fits s t → Turn g q pc t k out → Outcome moves k out

structure Following (g : Checked) (q : CheckedProc) (moves : Options Nat) where
  replies : Options Bool
  ok : ∀ x ∈ moves, Concludes g q x.1 x.2 replies

def Following.cons (first : Summary g q x.1 x.2) (rest : Following g q moves) : Following g q (x::moves) :=
  ⟨first.replies ++ rest.replies,by
    intro y mem
    rcases List.mem_cons.mp mem with eq | more
    · subst y
      exact Concludes.more first.ok (fun _ m => List.mem_append.mpr (.inl m))
    · exact Concludes.more (rest.ok _ more) (fun _ m => List.mem_append.mpr (.inr m))⟩

def Branch.finish (b : Branch g q pc s) (tail : Following g q b.moves) : Summary g q pc s :=
  ⟨tail.replies,by
    intro t fit
    have after_ {k y} (step : Turn g q pc t k y) :
        Stops g q k y ∧ ∀ {ok out}, Leaves g q ok out k y → Outcome tail.replies ok out := by
      obtain ⟨u,hit,agree⟩ := b.step fit step
      exact tail.ok _ hit agree
    refine ⟨stopsAt (b.calls fit) (fun step => (after_ step).1),?_⟩
    intro ok out run
    cases run with
    | here hit => cases b.continues _ hit
    | step turn rest => exact (after_ turn).2 rest⟩

def done (hit : q.code[pc]? = some (.ret b)) : Summary g q pc s :=
  ⟨[(b,s)],by
    intro t fit
    have no {k x} (step : Turn g q pc t k x) : False := by have := step.present; simp [edges,hit,Instr.successors,Instr.edges] at this
    refine ⟨stops (by rintro _ ⟨_,_,_,_,_,call⟩; simp [hit] at call) (fun step => (no step).elim),?_⟩
    intro bit out run
    cases run with
    | here eq => cases Option.some.inj (eq.symm.trans hit); exact Outcome.one fit
    | step turn => exact (no turn).elim⟩

def empty (no : ∀ b, q.code[pc]? ≠ some (.ret b)) (none : edges q pc = []) (calls : Children g q pc) : Branch g q pc s :=
  ⟨[],no,fun _ => calls.at_,by intro _ _ _ _ turn; have := turn.present; simp [none] at this⟩

def Jump (site : q.code[pc]? = some (.jump target)) : Branch g q pc s :=
  ⟨[(target,s)],by simp [site],by intro t fit _ _ _ _ _ _ _ _ eq; simp [site] at eq,by
    intro t k out fit turn
    cases turn with
    | jump hit => cases Option.some.inj (hit.symm.trans site); exact Outcome.one fit
    | op hit _ | refused hit _ | reply hit _ _ => simp [site] at hit⟩

def successor (y n : Nat) (b : Bool) := if b then y else n

def action (p : Primitive s op) (site : q.code[pc]? = some (.step op y n))
    (own : (op matches .call ..) = false) : Branch g q pc s :=
  ⟨p.possibilities.map (fun (b,x) => (successor y n b,x)),by simp [site],
    by intro _ _ _ _ _ _ _ _ _ _ eq; cases Option.some.inj (site.symm.trans eq); contradiction,by
    intro t k out fit turn
    cases turn with
    | jump hit => simp [site] at hit
    | refused hit _ | reply hit _ _ => cases Option.some.inj (site.symm.trans hit); contradiction
    | op hit raw =>
      cases Option.some.inj (hit.symm.trans site)
      obtain ⟨x,yes,h⟩ := p.covers fit raw
      exact ⟨x,List.mem_map.mpr ⟨_,yes,rfl⟩,h⟩⟩

def invoke (site : q.code[pc]? = some (.step (.call name ts ids []) y n))
    (child : Invocation g name (arguments s ids)) : Branch g q pc s :=
  ⟨child.replies.map (fun (b,x) => (successor y n b,recovered s ids x)),by simp [site],by
    intro t fit _ _ _ _ _ _ _ _ eq pre
    cases Option.some.inj (eq.symm.trans site)
    rw [prepare_empty] at pre
    cases pre
    exact child.quiet (fit.arguments ids),by
    intro t k out fit turn
    cases turn with
    | jump hit => simp [site] at hit
    | refused hit pre => cases Option.some.inj (hit.symm.trans site); simp [prepare_empty] at pre
    | op hit raw => cases Option.some.inj (hit.symm.trans site); contradiction
    | reply hit pre reply =>
      cases Option.some.inj (hit.symm.trans site)
      rw [prepare_empty] at pre
      cases pre
      obtain ⟨x,yes,rel⟩ := child.answers (fit.arguments ids) reply
      exact ⟨_,List.mem_map.mpr ⟨_,yes,rfl⟩,fit.recovered ids rel⟩⟩

end ViveProofs.Ownership.Termination.Propagation
