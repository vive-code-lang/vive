-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Paths.Results

namespace ViveProofs.Scheduling.Admission.Paths
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (Packet Denials)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals)
open Interleaving

private theorem checked {xs : List α} {f : α → Option β} {r : α → β → Prop}
    (correct : ∀ x y, f x = some y → ∀ z, z = y ↔ r x z) (all : xs.mapM f = some ys) :
    z ∈ ys ↔ ∃ x ∈ xs, r x z := by
  induction xs generalizing ys with
  | nil => cases all; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at all
    obtain ⟨y,got,all⟩ := Option.bind_eq_some.mp all
    obtain ⟨tail,each,eq⟩ := Option.bind_eq_some.mp all
    cases Option.some.inj eq
    simp only [List.mem_cons,ih each,correct _ _ got z]
    simp

private def eval (s : Source) (fuel : Nat) (name : String) (policy : RunPolicy) (args : Actuals)
    (m : Memory) (ds : Denials) :=
  ((s.program.serial policy ds).evaluate fuel name args m).map Prod.snd

private theorem answer (hit : eval src fuel name policy args m ds = some out) (z : Option Packet × Memory) :
    z = out ↔ Produced (.ok src) name policy ds args m z.1 z.2 := by
  obtain ⟨⟨_,a,b⟩,run,rfl⟩ := Option.map_eq_some.mp hit
  simp only [Produced,Except.map,Except.ok.injEq,exists_eq_left']
  constructor
  · intro eq; subst z
    exact Vive.Compiler.Correspondence.Lexical.Borrowed.Program.evaluate_iff.mpr ⟨_,_,run⟩
  · intro result_
    open Vive.Compiler.Correspondence.Lexical.Borrowed.Program in
    obtain ⟨_,_,other⟩ := evaluate_iff.mp result_
    exact congrArg Prod.snd ((sound other).unique (sound run))

/-- Evaluate the lexical program once per subset of named launch
    refusals. If every evaluation finishes, the list describes
    all possible answers and final memories. -/
def evaluate (src : Result Frontend) (fuel : Nat) (name : String) (policy : RunPolicy) (args : Actuals)
    (m : Memory) : Option (List (Option Packet × Memory)) := do
  let s ← (expand src name).toOption
  let names ← (Groups.listed s s.parents).toOption
  (Groups.subsets names).mapM (eval s fuel name policy args m)

theorem evaluated (h : evaluate src fuel name policy args m = some answers) :
    (v,final) ∈ answers ↔ Produces src name policy args m v final := by
  cases s : expand src name with
  | error => simp [evaluate,s,Except.toOption] at h
  | ok body =>
    cases n : Groups.listed body body.parents with
    | error => simp [evaluate,s,n,Except.toOption] at h
    | ok names =>
      simp [evaluate,s,n,Except.toOption] at h
      simp [Produces,Groups.Produces,s,n]
      simpa only [Groups.sublist] using checked (r := fun ds z => Produced (.ok body) name policy ds args m z.1 z.2)
        (z := (v,final)) (fun _ _ hit z => answer hit z) h

theorem Certificate.evaluated (c : Certificate src compiled root target nominal) {driver : Hosted.Driver σ} (ok : c.assumptions xs mem)
    (sample : evaluate src n root policy xs mem = some answers) :
    (v,final) ∈ answers ↔ HostResult compiled target policy driver cfg host xs mem v final :=
  (Paths.evaluated sample).trans (c.results ok)

theorem Certificate.packets (c : Certificate src compiled root target nominal) {driver : Hosted.Driver σ} (ok : c.assumptions xs mem)
    (sample : evaluate src n root policy xs mem = some answers) :
    packet ∈ answers.map Prod.fst ↔ ∃ final, HostResult compiled target policy driver cfg host xs mem packet final := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨v,m⟩,hit,rfl⟩
    exact ⟨m,(c.evaluated ok sample).mp hit⟩
  · rintro ⟨m,done⟩
    exact ⟨(packet,m),(c.evaluated ok sample).mpr done,rfl⟩

end ViveProofs.Scheduling.Admission.Paths
