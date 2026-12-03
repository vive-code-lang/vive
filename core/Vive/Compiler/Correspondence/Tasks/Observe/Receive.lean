-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Observe.Observer

namespace Vive.Compiler.Correspondence.Tasks.Observe
open Core Reference

open Reply (Buffer Outcome width)
open Prefix (Exit atPC)
open Library (word)
open Interleaving.Schedule (run)
open Interleaving (noGrants)
open Scheduler (Task)
open Calls (stage)

/-- The only states the source continuation can observe. A value
    transfers the complete ordered worker payload. A declined launch
    publishes the encoded error. A worker refusal exits the caller. -/
inductive Heard (m : Observer q e buf root outputs bytes) (parent : Option Reference.Value) : Outcome → Task → Prop where
  | values (view_ : s[root]? = some parent) (data_ : Reply.fields s (destinations e buf) = data) :
    Heard m parent (.values data) (.active (atPC q m.branch.success s bs))
  | declined (view_ : s[root]? = some parent) (data_ : Published s outputs bytes) :
    Heard m parent .declined (.returned (.returned true s) noGrants bs)
  | refused (view_ : s[root]? = some parent) :
    Heard m parent .refused (.returned (.returned false s) noGrants bs)

variable {e : Exit} {buf : Buffer} {out slots : Slots} {worker : CheckedProc}

private theorem handle (m : Observer q e buf root outputs bytes) (size : slots.size = width q)
    (valid : out[m.status]? = some (word code)) (parent : out[0]? = some base) :
    let back := (e.invoke q slots old).resume banks true out
    ∃ ticks t, run p cfg policy (.active back) w ticks = .ok (t,w) ∧ Heard m base (buf.outcome true out) t := by
  let s := (e.invoke q slots old).restore out
  let a := atPC q e.yes s banks
  obtain ⟨len,flag,view_,vals⟩ := m.restores (banks := old) size valid parent
  have marker := m.outcome valid
  rw [marker]
  by_cases zero : code = 0
  · simp only [zero,↓reduceIte] at flag ⊢
    have step := m.branch.continues (a := a) (p := p) (cfg := cfg) (policy := policy) (tick := 0) (w := w) flag
    change Scheduler.step p cfg policy 0 w (.active a) = .ok (.active (atPC q m.branch.success s banks),w) at step
    refine ⟨[0],.active (atPC q m.branch.success s banks),?_,.values view_ vals⟩
    change run p cfg policy (.active a) w [0] = _
    rw [run,step]; rfl
  · simp only [zero,↓reduceIte]
    by_cases denial : code = 4
    · simp only [denial,↓reduceIte] at flag ⊢
      obtain ⟨_,ran,view_,pub⟩ := m.branch.publishes (a := a) (p := p) (cfg := cfg) (policy := policy) (w := w)
        (i := 0) (j := 0) (last := 0) flag view_ len rfl (ticks := List.replicate _ 0) (List.length_replicate ..)
      exact ⟨_,_,ran,.declined view_ pub⟩
    · simp only [denial,↓reduceIte]
      exact ⟨[0,0,0],_,m.branch.trapped (a := a) flag zero denial rfl,.refused view_⟩

/-- Once the outer helper is ready to return, the actual caller
    restores its descriptor and handles that precise outcome.
    The post-worker world is preserved through the entire decode. -/
theorem Observer.receives (m : Observer q e buf root outputs bytes) (size : slots.size = width q)
    (done : worker.code[end_]? = some (.ret true))
    (valid : out[m.status]? = some (word code)) (parent : out[0]? = some base) :
    let call := e.invoke q slots old
    let result := stage (call.enter worker (e.arguments slots) banks) final_ end_ out
    ∃ ticks t, run p cfg policy (.active result) w ticks = .ok (t,w) ∧ Heard m base (buf.outcome true out) t := by
  let call := e.invoke q slots old
  obtain ⟨bs,step⟩ := call.returned (p := p) (cfg := cfg) (policy := policy) (w := w) (tick := 0)
    (banks := banks) (last := final_) (slots := out) (inputs := e.arguments slots) rfl done
  obtain ⟨ticks,t,run_,observed⟩ := handle (p := p) (cfg := cfg) (policy := policy) (w := w) (banks := bs)
    (old := old) m size valid parent
  exact ⟨0::ticks,t,by rw [run,step]; exact run_,observed⟩

end Vive.Compiler.Correspondence.Tasks.Observe
