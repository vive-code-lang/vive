-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Traversal
import ViveProofs.Concurrency.Confluence
import ViveProofs.Concurrency.Locality
import Vive.Core.Reference.Interleaving.Authority.Check
import Vive.Core.Declarations.Linked

/-! Produce a proof for all schedules on one concrete invocation of
    the source-selected nested partition. The comparison starts with
    a schedule that always prefers the left worker. -/
open Vive.Core Reference Interleaving
open ViveProofs.Concurrency.Confluence
open FrameOccupancy.Composition (Inputs Shaped layout)

private def args : Slots := #[some (.byteView ⟨0,1,7⟩),some (.word 2),some (.word 5),none,none]
private def initial : Memory := {regions := #[⟨#[40,0,0,0,0,0,0,0,50]⟩]}

private def signature : List (Ty × Bool) := [(.mutbytes,true),(.word,true),(.word,true),(.word,false),(.word,false)]

private def quality (records : List Record) (key : Ty × Bool) (x : Option Value) :=
  x.isSome = key.2 ∧ (key.2 = true → (key.1.isByteView → ∃ v, x = some (.byteView v)) ∧
    ∃ v, x = some v ∧ Shaped records (layout records key.1) v)

private theorem proper (records : List Record) (i : Nat) (hit : signature[i]? = some key) : quality records key args[i]! := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  change i < 5 at lt
  have pos : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases pos with rfl|rfl|rfl|rfl|rfl <;> cases hit
  · exact ⟨rfl,fun _ => ⟨fun _ => ⟨_,rfl⟩,_,rfl,.bytes⟩⟩
  all_goals first
    | exact ⟨rfl,fun _ => ⟨fun bad => by contradiction,_,rfl,.word⟩⟩
    | exact ⟨rfl,fun bad => by contradiction⟩

private theorem inputs {d : Proc} (sig : d.args.map (fun s => (s.ty,s.live)) = signature) : Inputs rs d args := by
  have count := congrArg List.length sig
  have fit (i : Nat) (s : Slot) (h : d.args[i]? = some s) : quality rs (s.ty,s.live) args[i]! :=
    proper rs i (by rw [←sig,List.getElem?_map,h]; rfl)
  refine ⟨by simpa [args,signature] using count.symm,?_,?_,?_⟩
  · intro i s seen
    rw [←CallInventory.value_eq_join]
    exact (fit i s seen).1
  · exact fun i s hit live => ((fit i s hit).2 live).1
  · exact fun i s hit live => ((fit i s hit).2 live).2

private def expected (slots : Slots) (m : Memory) :=
  (readArg slots (.reg 3)).toOption = some 0 ∧ (readArg slots (.reg 4)).toOption = some 232 ∧
    m.regions[0]!.data = #[40,1,1,2,2,2,3,3,50]

private instance (s m) : Decidable (expected s m) := by unfold expected; infer_instance

private def turns := 99

private def Behavior (p : Checked) :=
  ∃ q, p.findProc? "run" = some q ∧
    let start := Runnable.boot q args initial
    ∀ ticks, (∀ {s hs bs w}, Schedule.run p {} {} start.1 start.2 ticks = .ok (.returned s hs bs,w) → turns ≤ ticks.length) ∧
      (turns ≤ ticks.length → ∃ slots hs bs w,
        Schedule.run p {} {} start.1 start.2 ticks = .ok (.returned (.returned true slots) hs bs,w) ∧ expected slots w.memory)

private def check (p : Checked) : Option (PLift (Behavior p)) := do
  let src := p.declarations
  let scope ← (Hosted.certify src p "run").toOption
  let auth ← (Authority.certify p).toOption
  let ready ← (Runnable.certify src p "run" scope.proc scope.frame.names scope.resolved auth).toOption
  let start := Runnable.boot scope.proc args initial
  let witness ← witness? p {} {} start.1 start.2 (List.replicate 200 0)
  if closed : p.procs.all (·.decl.nativeLeaf.isNone) then
    if sig : scope.proc.decl.args.map (fun s => (s.ty,s.live)) = signature then
      if fit : Compatible (fields witness.history) then
        if outcome : witness.horizon = turns ∧ witness.ok = true ∧
            expected witness.slots (perform (fields witness.history) initial) then
          return ⟨by
            obtain ⟨reply,accepts⟩ := Runnable.localProviders (names := scope.frame.names) (driver := Hosted.closed) closed
            have progress : Runnable.Progress p {} {} scope.proc args initial Hosted.closed () (fun _ _ => true) :=
              Runnable.ordinary scope ready (inputs sig) reply accepts
            refine ⟨scope.proc,scope.resolved,fun ticks => ⟨?_,?_⟩⟩
            · intro _ _ _ _ ran
              exact outcome.1 ▸ witness.completion.duration ran
            · intro enough
              obtain ⟨_,_,_,ran,mem⟩ := witness.run fit progress (ticks := ticks) (outcome.1.symm ▸ enough)
              rw [outcome.2.1] at ran
              exact ⟨_,_,_,_,ran,by rw [mem]; exact outcome.2.2⟩⟩
  none

run_cmd
  let files ← Vive.Source.load "../../surface/tests/concurrency/scopes/partition.vive"
  let cert ← IO.ofExcept (ViveProofs.Traversal.certify files "run")
  let p := cert.1.selected.graph
  let some _ := check p | throwError "missing schedule-independent partition result"
  unless Vive.Core.Reference.Locality.supports p do throwError "missing serial partition replay"
  let procs := p.procs.map fun q =>
    if q.decl.name != "run" then q else
      {q with decl := {q.decl with args := q.decl.args.modify 0 fun a => {a with ty := .bytes}}}
  if Vive.Core.Reference.Locality.supports {p with procs} then
    throwError "a read-only input delegated a writable window"
