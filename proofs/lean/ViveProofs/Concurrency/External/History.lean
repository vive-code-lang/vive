-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.Progress

/-! Record the replies on a finite schedule. A successful history
    validates each actual reply, including suspension. Every prefix
    can take an internal step or expose its next typed request. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

variable {σ : Type} {e : Session σ} {driver : Driver σ}

inductive History (e : Session σ) (driver : Driver σ) : Task → State σ → List Nat → Task → State σ → Prop where
  | empty : History e driver t s [] t s
  | step (clean : Honors e driver i t s) (ran : e.step driver i t s = .ok (u,v))
      (more : History e driver u v rest last m) : History e driver t s (i::rest) last m

variable {s : State σ}

theorem Session.next (e : Session σ) : e.run driver t s (i::ts) =
    (e.step driver i t s >>= fun (u,z) => e.run driver u z ts) := rfl

theorem History.run (trace : History e driver t s ticks u z) : e.run driver t s ticks = .ok (u,z) := by
  induction trace with
  | empty => rfl
  | step _ ran _ ih => rw [Session.next,ran]; exact ih

theorem History.valid (trace : History e driver t s ticks u z) (h : Valid e t s) : Valid e u z := by
  induction trace with
  | empty => exact h
  | step ok ran _ ih => exact ih ((h.next _).retains ok ran)

theorem History.append (front : History e driver t s xs u z) (end_ : History e driver u z ys v w) :
    History e driver t s (xs++ys) v w := by
  induction front with
  | empty => exact end_
  | step ok run _ ih => exact .step ok run (ih end_)

theorem History.failed (path : History e driver t s before u v) (fail : e.run driver u v after = .error why) :
    e.run driver t s (before++after) = .error why := by
  induction path with
  | empty => exact fail
  | step _ ran _ ih => rw [List.cons_append,Session.next,ran]; exact ih fail

def Request.delivers (r : Request) (e : Session σ) (driver : Driver σ) (host : σ) :=
  ∃ reply after, r.reply driver host = .ok (reply,after) ∧ e.permits r host reply after

def Rejects (e : Session σ) (driver : Driver σ) (host : σ) (r : Request) :=
  ∃ reply after, r.reply driver host = .ok (reply,after) ∧ ¬e.permits r host reply after

theorem Request.invalid (bad : ¬r.delivers e driver host) :
    (∃ msg, r.reply driver host = .error msg) ∨ Rejects e driver host r := by
  cases h : r.reply driver host with
  | error msg => exact .inl ⟨msg,rfl⟩
  | ok pair => exact .inr ⟨_,_,h,fun ok => bad ⟨_,_,h,ok⟩⟩

private theorem Next.choice (v : Next e i t s) :
    (∃ u z, Honors e driver i t s ∧ e.step driver i t s = .ok (u,z)) ∨
    (∃ r, e.inspect i t s.1 = .ok (t,s.1,some r) ∧ ¬r.delivers e driver s.2) := by
  cases v with
  | move observed step _ =>
    refine .inl ⟨_,_,?_,step driver s.2⟩
    intro _ _ _ seen _
    cases observed.symm.trans seen
  | @request r seen offered =>
    by_cases valid : r.delivers e driver s.2
    · obtain ⟨ans,after,reply,ok⟩ := valid
      obtain ⟨_,k,_,uses,_⟩ := offered
      refine .inl ⟨(k ans).1,((k ans).2,after),?_,(uses driver s.2).trans (by rw [reply]; rfl)⟩
      intro _ _ _ found other
      cases seen.symm.trans found
      cases reply.symm.trans other
      exact ok
    · exact .inr ⟨r,seen,valid⟩

/-- The first unfulfilled request, after a history of valid replies. -/
def Boundary (e : Session σ) (driver : Driver σ) (t : Task) (s : State σ) (ticks : List Nat) (P : Request → σ → Prop) :=
  ∃ before i rest u z r, ticks = before++i::rest ∧ History e driver t s before u z ∧
    e.inspect i u z.1 = .ok (u,z.1,some r) ∧ P r z.2

theorem Valid.traverse (v : Valid e t s) (ts : List Nat) :
    (∃ u z, History e driver t s ts u z) ∨ Boundary e driver t s ts (fun r host => ¬r.delivers e driver host) := by
  induction ts generalizing t s with
  | nil => exact .inl ⟨_,_,.empty⟩
  | cons i rest ih =>
    have next := v.next i
    rcases next.choice (driver := driver) with ⟨u,z,clean,one⟩ | ⟨r,seen,bad⟩
    · rcases ih (next.retains clean one) with ⟨_,_,more⟩ | ⟨before,j,tail,u,v,r,rfl,h,seen,bad⟩
      · exact .inl ⟨_,_,.step clean one more⟩
      · exact .inr ⟨i::before,j,tail,u,v,r,rfl,.step clean one h,seen,bad⟩
    · exact .inr ⟨[],i,rest,t,s,r,rfl,.empty,seen,bad⟩

end ViveProofs.Concurrency.External
