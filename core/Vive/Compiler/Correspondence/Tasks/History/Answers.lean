-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Receipt

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Activation)
open Scheduling (Side)
open Prefix (Values Demand)
open Reply (Outcome signature)

def Returned.payload (r : Returned) (d : Demand) := Reply.fields r.slots (signature d).slots

theorem Returned.value_eq (r : Returned) (d : Demand) :
    r.value d = if r.ok then .values (r.payload d) else .refused := rfl

structure Answer where
  address : List Side
  worker : Demand
  window : ByteView
  start : Activation
  returned : Returned

def Answer.answered (p : Checked) (values : Values) (log : List Stamp) (tag : Bool) (a : Answer) :=
  Assignment values a.worker a.window a.start ∧ Part p a.address log (.active a.start) a.returned ∧ a.returned.ok = tag

def Answer.payload (a : Answer) := a.returned.payload a.worker

def launched (fore : Option Demand) (windows : List ByteView) (last : ByteView) :=
  if fore.isSome then windows ++ [last] else windows

def Complete (p : Checked) (v : Values) (log : List Stamp) (jobs : List Demand) (windows : List ByteView)
    (results : List (Option Reference.Value)) :=
  ∃ answers : List Answer, answers.map Answer.worker = jobs ∧ answers.map Answer.window = windows ∧
    (∀ a ∈ answers, a.answered p v log true) ∧ results = answers.reverse.flatMap Answer.payload

def Declined (log : List Stamp) (worker : Demand) :=
  ∃ path a site, Parallel.site a.frame.proc a.frame.pc = .ok site ∧ site.right.name = worker.target.name ∧ declined a site path log

private def answer (_ : Assignment v d w a) (_ : Part p addr log (.active a) reply) : Answer := ⟨addr,d,w,a,reply⟩

variable {r : Returned}

private theorem combine_result (eq : Reply.combine prev (r.value d) = .values payload) :
    ∃ xs, prev = .values xs ∧ r.ok = true ∧ payload = xs ++ r.payload d := by
  rw [Returned.value_eq] at eq
  split at eq <;> cases prev <;> cases eq
  exact ⟨_,rfl,by assumption,rfl⟩

private theorem combine_denial (eq : Reply.combine prev (r.value d) = .declined) :
    prev = .declined ∧ r.ok = true := by
  rw [Returned.value_eq] at eq
  split at eq <;> cases prev <;> cases eq
  exact ⟨rfl,by assumption⟩

private theorem combine_failure (eq : Reply.combine prev (r.value d) = .refused) :
    prev = .refused ∨ r.ok = false := by
  rw [Returned.value_eq] at eq
  split at eq
  · cases prev <;> cases eq
    exact .inl rfl
  · exact .inr (Bool.eq_false_iff.mpr (by assumption))

/-- On success every lexical role has an actual successful answer.
    The generated payload stores groups from the foreground back
    to the first launch, keeping each group's field order. -/
theorem Receipt.values (r : Receipt p v log addr jobs fore windows last result) (ok : result = .values xs) :
    Complete p v log (jobs ++ fore.toList) (launched fore windows last) xs := by
  induction r generalizing xs with
  | idle => cases ok; exact ⟨[],rfl,rfl,by simp,rfl⟩
  | foreground who run =>
    rw [Returned.value_eq] at ok
    split at ok <;> cases ok
    refine ⟨[answer who run],rfl,rfl,?_,by simp [Answer.payload,answer]⟩
    simp only [List.mem_singleton,forall_eq]
    exact ⟨who,run,by assumption⟩
  | unstarted => cases ok
  | forked _ _ who _ run _ _ ih =>
    obtain ⟨payload,returned,yes,rfl⟩ := combine_result ok
    obtain ⟨answers,names,views,all,rfl⟩ := ih returned
    let first := answer who run
    have live : first.answered p v log true := ⟨who,run,yes⟩
    refine ⟨first :: answers,by simp [first,names,answer],?_,?_,by simp [Answer.payload,first,answer]⟩
    · simp only [List.map_cons,views,launched]
      split <;> rfl
    · intro a h
      rcases List.mem_cons.mp h with rfl | mem
      · exact live
      · exact all a mem

/-- A scope refusal identifies a concrete worker on the original
    selected trace that refused out of its call. -/
theorem Receipt.refused (r : Receipt p v log addr jobs fore windows last result) (ok : result = .refused) :
    ∃ a : Answer, a.answered p v log false ∧ a.worker ∈ jobs ++ fore.toList := by
  induction r with
  | idle | unstarted => cases ok
  | foreground who ran =>
    rw [Returned.value_eq] at ok
    split at ok <;> cases ok
    exact ⟨answer who ran,⟨who,ran,Bool.eq_false_iff.mpr (by assumption)⟩,by simp [answer]⟩
  | forked _ _ who _ ran _ _ ih =>
    rcases combine_failure ok with yes | no
    · obtain ⟨a,h,mem⟩ := ih yes
      exact ⟨a,h,List.mem_cons_of_mem _ mem⟩
    · exact ⟨answer who ran,⟨who,ran,no⟩,List.mem_cons_self⟩

/-- Launch error identifies the first declined job after a
    possibly empty prefix of successful lexical workers. -/
theorem Receipt.declined (r : Receipt p v log addr jobs fore windows last result) (ok : result = .declined) :
    ∃ (prefix_ : List Answer) (worker : Demand) (rest : List Demand), jobs = prefix_.map Answer.worker ++ worker :: rest ∧
      (∀ a ∈ prefix_, a.answered p v log true) ∧ Declined log worker := by
  induction r with
  | idle => cases ok
  | foreground =>
    rw [Returned.value_eq] at ok
    split at ok <;> cases ok
  | unstarted site name seen => exact ⟨[],_,_,rfl,by simp,_,_,_,site,name,seen⟩
  | forked _ _ who _ ran _ _ ih =>
    obtain ⟨rest,yes⟩ := combine_denial ok
    obtain ⟨xs,worker,tail,jobs,all,rejected⟩ := ih rest
    let a := answer who ran
    have seen : a.answered p v log true := ⟨who,ran,yes⟩
    exact ⟨a::xs,worker,tail,by simp [jobs,a,answer],by simpa using ⟨seen,all⟩,rejected⟩

end Vive.Compiler.Correspondence.Tasks.History
