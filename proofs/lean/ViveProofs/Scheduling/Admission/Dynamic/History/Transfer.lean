-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Replay

namespace ViveProofs.Scheduling.Admission.Dynamic.History
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open SmallStep (Activation Code Dispatch Tick Path Finite start dispatch)
open Borrowed (Actuals)

variable {src : Borrowed.Program} {pol : RunPolicy}

variable {f : Offer σ} {g : Offer τ} {a b : Memory × σ}

private theorem emit : Replaces (send src pol f) (send src pol g) Prod.snd (fun a v => (a.1,v)) f g := by
  intro site req args a c b one
  cases req
  case launch group name =>
    obtain ⟨bit,got,restore,child⟩ := one
    refine ⟨[⟨group,name,bit⟩],⟨_,got,rfl⟩,?_⟩
    rintro x z ⟨_,choice,rfl⟩
    exact ⟨bit,choice,restore,child⟩
  all_goals exact ⟨[],one.2.symm,fun _ _ eq => ⟨one.1,eq.symm⟩⟩

/-- Every finite lexical prefix has a chronological list of
    named launches. Supplying those votes with a different
    admission service reaches the same lexical command. -/
theorem trace_iff :
    Path (send src pol f) c (m,x) q (n,z) ↔
      ∃ log, Reads f x log z ∧ Path (send src pol byName) c (m,log) q (n,[]) := by
  constructor
  · intro h
    obtain ⟨log,read,go⟩ := transport (emit (g := byName)) h
    exact ⟨log,read,go log [] (by simp)⟩
  · rintro ⟨log,read,h⟩
    obtain ⟨ls,names,run⟩ := transport (emit (g := f)) h
    simp only [named_iff,List.append_nil] at names
    subst ls
    exact run _ _ read

theorem runs_iff :
    Runs src pol f k xs (m,x) v (n,z) ↔ ∃ log, Reads f x log z ∧ Issued src k pol xs m log v n :=
  trace_iff

theorem produced_iff :
    (Dynamic.source src pol).produces k xs (m,bits) v (n,rest) ↔
      ∃ log, bits = pack (votes log) rest ∧ Issued src k pol xs m log v n := by
  rw [dynamic_iff,runs_iff]
  simp only [stream_iff]

theorem marked_iff :
    (Dynamic.source src pol).produces k xs (m,pack xs_ marker) v (n,marker) ↔
      ∃ log, xs_ = votes log ∧ Issued src k pol xs m log v n := by
  rw [produced_iff]
  exact exists_congr fun _ => and_congr_left fun _ => ⟨packed,fun e => congrArg (pack · marker) e⟩

end ViveProofs.Scheduling.Admission.Dynamic.History
