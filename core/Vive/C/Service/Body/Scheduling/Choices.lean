-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Creation

/-!
# Every transition of a parsed worker state

Enumerate one representative per task leaf. Invalid attempts prevent the
expansion from succeeding. Waiting attempts stay in place, and the list
of outgoing moves contains every possible next state of a moving turn.
-/
namespace Vive.C.Service.Body.Scheduling


open Runtime.Service (RunOptions)

def offers (defs : Definitions) (started : Starts) (s : State) : List (Effect (Option Turn)) :=
  (started.indices s.1).map (look defs started s)

def attempt (defs : Definitions) (cfg : RunOptions) (started : Starts) (s : State) (tick : Nat) :=
  (look defs started s tick).run cfg

def Quiet (defs : Definitions) (cfg : RunOptions) (started : Starts) (s : State) :=
  ∀ tick, attempt defs cfg started s tick = some .still

def Advances (defs : Definitions) (cfg : RunOptions) (started : Starts) (s t : State) :=
  ∃ tick, attempt defs cfg started s tick = some (.move t)

def Valid (defs : Definitions) (cfg : RunOptions) (started : Starts) (s : State) :=
  ∀ tick, ∃ turn, attempt defs cfg started s tick = some turn

private def target : Option Turn → Option State
  | some (.move s) => some s
  | _ => none

def expand (defs : Definitions) (cfg : RunOptions) (started : Starts) (s : State) : Option (List State) :=
  let events := (offers defs started s).map (Effect.run cfg)
  if events.all Option.isSome then some (events.filterMap target) else none

theorem offered : e ∈ offers defs started s ↔ ∃ i, look defs started s i = e := by
  constructor
  · intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    exact ⟨i,eq⟩
  · rintro ⟨i,rfl⟩
    exact List.mem_map.mpr (selection started s i)

private theorem event : x ∈ (offers defs started s).map (Effect.run cfg) ↔ ∃ i, attempt defs cfg started s i = x := by
  rw [List.mem_map]
  constructor
  · rintro ⟨e,h,eq⟩
    obtain ⟨i,rfl⟩ := offered.mp h
    exact ⟨i,eq⟩
  · rintro ⟨i,eq⟩
    exact ⟨_,offered.mpr ⟨i,rfl⟩,eq⟩

private theorem target_eq : target x = some s ↔ x = some (.move s) := by
  cases x with
  | none => simp [target]
  | some t => cases t <;> simp [target]

theorem expansion (ok : expand defs cfg started s = some children) :
    Valid defs cfg started s ∧ ∀ t, t ∈ children ↔ Advances defs cfg started s t := by
  unfold expand at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i every
  cases Option.some.inj ok
  constructor
  · intro tick
    exact Option.isSome_iff_exists.mp (List.all_eq_true.mp every _ (event.mpr ⟨tick,rfl⟩))
  · intro t
    simp only [List.mem_filterMap,target_eq,exists_eq_right,event,Advances]

theorem quiet (ok : expand defs cfg started s = some []) : Quiet defs cfg started s := by
  obtain ⟨good,mem⟩ := expansion ok
  intro tick
  obtain ⟨turn,eq⟩ := good tick
  cases turn with
  | still => exact eq
  | move t => exact (List.not_mem_nil ((mem _).mpr ⟨tick,eq⟩)).elim

theorem stopped (h : s.1.stopped) : Quiet defs cfg started s := by
  rcases s with ⟨task,w⟩
  cases task <;> simp_all [Task.stopped,Quiet,attempt,look,visit,Effect.run]

theorem fired (h : attempt defs cfg started s i = some turn) :
    (step defs (started.select i).1 (started.select i).2 s).run cfg = some (turn.apply s) := by
  rw [step,Effect.run_map]
  change (attempt defs cfg started s i).map _ = _
  simp [h]

end Vive.C.Service.Body.Scheduling
