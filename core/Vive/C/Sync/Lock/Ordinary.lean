-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Completion

/-! Choose an ordinary single-threaded execution from the hook results. The first blocking acquisition is uncontended and reports success. The second, nonblocking acquisition may be declined. The count load following the same thread’s release sees zero. The root then recovers the final word. -/
namespace Vive.C.Sync.Lock

variable {h : Heap} {e : Choices}

def Choices.keys (e : Choices) := Keys.mk (e.data.getD 0) (e.source.key.getD 0)

def Choices.path (e : Choices) :=
  if e.data.isNone then PathKind.exhausted
  else if e.source.key.isNone || !e.source.initialized then .refused
  else .worked 0 (!e.source.denied) 0

def Choices.usual (e : Choices) : Service := fun _ request =>
  let off := match request with | .lock _ w => w == 0 && e.source.denied | _ => false
  {e with source := {e.source with denied := off,observed := none}}

def Choices.valid (h : Heap) (e : Choices) :=
  ∀ data, e.data = some data → h.cells data = none ∧ data ≠ 0 ∧ legal h.shared e.source.key

theorem Choices.ready (ok : valid h e) : Ready h e.keys e.path := by
  cases a : e.data with
  | none => simp [Ready,path,a]
  | some data =>
    obtain ⟨free,pos,lock⟩ := ok data a
    cases k : e.source.key with
    | none => simp [Ready,path,keys,Room,a,k,free,pos]
    | some key =>
      obtain ⟨empty,nonzero⟩ := lock key k
      cases pick : e.source.initialized <;> simp [Ready,path,keys,Room,Open,a,k,pick,free,pos,empty,nonzero]

theorem Choices.supplied (ok : valid h e) :
    offers h e.source.actor e.usual 0 ((values c n e.keys).events e.path) := by
  cases a : e.data with
  | none => simp [offers,Values.events,path,compatible,usual,a]
  | some data =>
    obtain ⟨_,_,lock⟩ := ok data a
    by_cases opened : e.source.key.isNone || !e.source.initialized
    · have rejected : e.source.key = none ∨ e.source.initialized = false := by simpa using opened
      simp [offers,Values.events,Values.refused,Values.allocation,Values.release,Values.empty,path,compatible,
        usual,keys,values,a,opened,lock,rejected]
    · obtain ⟨key,pick⟩ : ∃ k, e.source.key = some k := by
        cases key : e.source.key <;> simp [key] at *
      have init : e.source.initialized := by simpa [pick] using opened
      cases try_ : e.source.denied <;>
        simp [offers,Values.events,Values.creation,Values.allocation,Values.edits,Values.try_,Values.update,
          Values.busy,Values.empty,Values.retirement,Values.release,path,compatible,usual,keys,values,a,pick,init,try_]

theorem Choices.limit (e : Choices) : ((values c n e.keys).events e.path).length ≤ 15 := by
  unfold path
  split
  · exact Nat.le_of_lt (by change 1 < 15; decide)
  split
  · change 5 ≤ 15; decide
  · cases e.source.denied <;> first | (change 15 ≤ 15; decide) | (change 12 ≤ 15; decide)

def Choices.answer (e : Choices) (cfg : Config) (arg : UInt64) :=
  if e.data.isSome && e.source.key.isSome && e.source.initialized then some (cfg.final_ arg (!e.source.denied)) else none

theorem Choices.result (e : Choices) : (values c n e.keys).answer e.path = e.answer c n := by
  cases data : e.data <;> cases lock : e.source.key <;> cases init : e.source.initialized <;> cases denied_ : e.source.denied <;>
    simp [path,answer,Values.answer,Values.result,values,data,lock,init,denied_,Config.final_]

theorem Plan.ordinary (lib : Library header text) (pl : Plan p sym c) (opts : Choices.valid h e) (n : UInt64) :
    ∃ es, execute p sym header text modes (args n) e.usual h 15 =
      some ⟨returned n (e.answer c n),(values c n e.keys).events e.path,h,es⟩ := by
  obtain ⟨es,_,ok⟩ := pl.completes (n := n) lib (Choices.ready opts) (Choices.supplied opts) (Choices.limit e)
  rw [Choices.result] at ok
  exact ⟨es,ok⟩

end Vive.C.Sync.Lock
