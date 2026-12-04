-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Convergence
import Vive.Compiler.Correspondence.Lexical.Termination.Replay.Paths
import Vive.Compiler.Correspondence.Lexical.Termination.Replay.Status

/-! The exact observation of a pure lexical execution is determined by
    its verified outcome. The argument packet is supplied by the caller.
    The theorem transfers it to the compiler's selected worker, including
    the absence of pending native operations, a block, or a fault. -/
namespace ViveProofs.Expressions.Classification
open Vive.Core Vive.Compiler.Correspondence Lexical
open Termination.Replay
open Region.Reference (World)
open Borrowed (Actuals)

abbrev Outcome := Answer (Option Packet)

def observation (result : Outcome) (initial : World σ) : Protocol.Observation σ :=
  match result with
  | .result v => .result v initial
  | .infinite => .diverges

variable {p : Borrowed.Program} {key : String} {args : Actuals} {out : Outcome} {oracle : Reference.Provider.Oracle σ}
    {src : Result Borrowed.Program} {policy : RunPolicy} {enabled : Bool} {initial : World σ} {obs : Protocol.Observation σ}

private theorem same (run : Is (direct p) (SmallStep.start p key args) out) :
    Protocol.lexical ((p.serial policy).on (.host enabled oracle)) key args initial obs ↔ obs = observation out initial := by
  let grant := (p.serial policy).grant
  let ch := Borrowed.Channel.host enabled oracle
  have force : Isolates (direct p) (sender p grant ch) := isolates p grant ch
  cases obs with
  | result v z =>
    change SmallStep.Finite (sender p grant ch) (SmallStep.start p key args) initial v z ↔ _
    cases out with
    | result w => simpa [observation] using answer force (x := v) (z := z) (m := initial) run
    | infinite =>
      constructor
      · exact fun fin => (unfinished force run fin).elim
      · intro bad; cases bad
  | diverges =>
    change SmallStep.Endless (sender p grant ch) (SmallStep.start p key args) initial ↔ _
    cases out with
    | result _ =>
      constructor
      · exact fun inf => ((normal force run).no_infinite inf).elim
      · intro bad; cases bad
    | infinite => exact ⟨fun _ => rfl,fun _ => endless force run⟩
  | request =>
    constructor
    · intro hit
      exact (run.quiet force (fun _ _ _ _ _ => id) hit).elim
    · intro bad; cases out <;> cases bad
  | fault =>
    constructor
    · exact False.elim
    · intro bad; cases out <;> cases bad
  | blocked =>
    constructor
    · exact fun hit => (SmallStep.unstalled.mpr (run.live force) hit).elim
    · intro bad; cases out <;> cases bad

def Predicts (src : Result Borrowed.Program) (name : String) (xs : Actuals) (outcome : Outcome) :=
  ∃ p, src = .ok p ∧ isInput p name xs ∧ Is (direct p) (SmallStep.start p name xs) outcome

theorem Predicts.accepted (f : Predicts src key args out) : Execution.Accepted src key args nominal := by
  obtain ⟨p,read,⟨d,entry,got,ok⟩,_⟩ := f
  exact ⟨p,d,read,entry,got,fun _ => ok⟩

theorem Predicts.source (f : Predicts src key args out) :
    Protocol.source src key enabled policy oracle args initial obs ↔ obs = observation out initial := by
  obtain ⟨p,read,_,verified⟩ := f
  simpa [Protocol.source,read] using same (oracle := oracle) (enabled := enabled)
    (policy := policy) (initial := initial) (obs := obs) verified

variable {α : Type} {meaning : α → Borrowed.Program} {t : Result α} {name target : String} {built : Result Checked}
    {nominal : Bool} {fmt : α → Encoding}

theorem Predicts.compiled (f : Predicts (t.map meaning) name args out)
    (c : Views.Translation meaning t built name target enabled nominal fmt) (provider : enabled → HostFrame.conforms c.graph oracle) :
    Protocol.deployed built target (fmt c.front) policy oracle args initial obs ↔ obs = observation out initial :=
  (Protocol.compiled_iff c f.accepted provider).symm.trans f.source

def predict (src : Result Borrowed.Program) (name : String) (xs : Actuals) (depth visits : Nat) :
    Option {out : Outcome // Predicts src name xs out} := do
  match src with
  | .error _ => none
  | .ok p =>
    match k : p name with
    | none => none
    | some d =>
      if ok : (d.decl.params.read xs).isSome ∧ d.decl.inputs.contains (Borrowed.packet xs) then
        let proof ← run p visits depth name xs
        return ⟨proof.outcome,p,rfl,⟨d,k,ok⟩,proof.checked⟩
      else none

end ViveProofs.Expressions.Classification
