-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Bindings
import ViveProofs.Scheduling.Scope.Usage.Captures

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open Vive.Surface.Concurrency (Worker)
open ViveProofs.Parser (Reads reads_bind)

def labels (ws : List Worker) := ws.map (·.name.text)

/-- Before the foreground all pending names have been bound in
    the lexical scope of the launch list. -/
def Registered (s : Problem) := ∀ x, owed s x ≠ 0 → x ∈ s.scope

private theorem register (ok : Reads (bindObservation name) s v t) :
    depth s = depth t ∧ t.scope = s.scope.insert name.text := by
  unfold bindObservation at ok
  obtain ⟨_,q,_,run⟩ := (reads_bind ..).mp ok
  cases ‹Reads (fresh none) _ _ _›
  simp [ViveProofs.Parser.reads_ite,and_assoc] at run
  obtain ⟨_,rfl,rfl⟩ := run
  exact ⟨rfl,rfl⟩

private theorem inserted (ok : Reads (bindObservation name) s v t) (owned : Registered s) :
    depth s = depth t ∧ Registered t ∧ ∀ x, owed t x = owed s x + [name.text].count x := by
  obtain ⟨fresh,info,_⟩ := registered ok
  obtain ⟨d,bound⟩ := register ok
  have empty_ : owed s name.text = 0 := by
    by_cases h : owed s name.text = 0
    · exact h
    · exact (fresh (owned _ h)).elim
  refine ⟨d,?_,?_⟩
  · intro x owes
    rw [bound]
    by_cases e : name.text = x
    · subst x; simp
    have : owed s x ≠ 0 := by simpa [owed,info,e] using owes
    simpa [e] using owned x this
  · intro x
    by_cases e : name.text = x
    · subst x
      rw [empty_]
      simp [owed,info]
    · simp [owed,info,e]

/-- Each launch contributes one outstanding observation. Its call
    checks only lexical snapshots and preserves the live names. -/
theorem acquire (h : Acquired ws s t) (well : entered s) (live : Registered s) (calls : ∀ w ∈ ws, ofExpr w.call = idle) :
    depth s = depth t ∧ Registered t ∧ ∀ x, owed t x = owed s x + (labels ws).count x := by
  induction h with
  | nil => exact ⟨rfl,live,by simp [labels]⟩
  | @child s _ u _ v _ _ w binding call _ ih =>
    obtain ⟨same,known,added⟩ := inserted binding live
    have good : entered u := by unfold entered at *; rwa [←same]
    have read := (expression _ _).success call
    rw [calls _ (.head _)] at read
    have keep := read.retains good
    have named : Registered v := by
      intro x due
      rw [←keep] at due
      rw [←read.frame.names rfl]
      exact known x due
    obtain ⟨rest,names,acc⟩ := ih (read.frame.inside ▸ good) named (fun w h => calls w (.tail _ h))
    refine ⟨same.trans (read.frame.depth.trans rest),names,fun x => ?_⟩
    rw [acc,←keep,added]
    simp only [labels,List.map_cons,List.count_cons,List.count_nil]
    omega

theorem foreground (h : Prepared f s t) (calls : ∀ w, f = some w → ofExpr w.call = idle) :
    Follows false idle s t := by
  cases h with
  | idle => exact .copy rfl rfl rfl
  | call context value bound =>
    have apart := (annotation_still (keep := false) _).success context
    have read := (expr _ _).success value
    rw [calls _ rfl] at read
    simpa using (apart.followed read).followed ((bind_still ..).success bound)

end ViveProofs.Scheduling.Scope.Usage
