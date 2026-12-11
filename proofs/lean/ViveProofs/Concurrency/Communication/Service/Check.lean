-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import ViveProofs.Concurrency.Communication.Service.Priority

/-! Choose one candidate terminal observation for each class of
    options. Confirm it by traversing every productive transition
    from the initial state and splitting any additional questions. -/
namespace ViveProofs.Concurrency.Communication.Service
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Service.Launch (Domain)

open Interference.Full (Stock)

private def verify [DecidableEq α] (x : Input α) (val : α) (fuel : Nat) (s : Stock) (h : Domain) :
    Result (PLift (Applicable h (MatchesValue x val s))) :=
  match end_ : final? x s with
  | some seen =>
    if eq : seen = val then .ok ⟨fun _ _ => finished (end_.trans (congrArg some eq))⟩
    else .error "different worker orders produced different results"
  | none => match fuel with
    | 0 => .error "a productive path exceeds the service bound"
    | n+1 => do
      if let some u := prefer? x.graph s x.admitted then
        let more ← verify x val n u.val h
        return ⟨fun cfg ok => preferred end_ u.property (more.down cfg ok)⟩
      let all ← Vive.Certification.all (P := fun k => Applicable h (Rest x val k)) (fun k => branch h k.query fun hs same =>
        match move : k.take hs.value with
        | .error msg =>
          return ⟨fun cfg ok u ran => by rw [k.agrees (same cfg ok),move] at ran; cases ran⟩
        | .ok t => do
          let more ← verify x val n t hs
          return ⟨fun cfg ok u ran => by
            rw [k.agrees (same cfg ok),move] at ran
            cases ran
            exact more.down cfg ok⟩) (choices x.graph s x.admitted)
      return ⟨fun c ok => rest end_ (fun k member => all.down k member c ok)⟩

private def first {P : RunOptions → Prop} (go : Stock → (h : Domain) → Result (PLift (Applicable h P)))
    (xs : List Choice) (h : Domain) : Result (PLift (Applicable h P)) :=
  match xs with
  | [] => .error "no productive successor"
  | k::ks => branch h k.query fun hs _ =>
    match k.take hs.value with
    | .error _ => first go ks hs
    | .ok t => go t hs

private def Goal (x : Input α) (cfg : RunOptions) := ∃ val, MatchesValue x val x.initial cfg

private def find [DecidableEq α] (x : Input α) (bound fuel : Nat) (s : Stock) (h : Domain) :
    Result (PLift (Applicable h (Goal x))) :=
  match final? x s with
  | some val => do
    let all ← verify x val bound x.initial h
    return ⟨fun cfg ok => ⟨val,all.down cfg ok⟩⟩
  | none => match fuel with
    | 0 => .error "unable to establish a candidate service result"
    | n+1 => first (fun t hs => find x bound n t hs) (choices x.graph s x.admitted) h

def Unique (x : Input α) (cfg : RunOptions) (val : α) :=
  ∀ {ticks s h b w}, (x.source cfg).run ticks = .ok (.returned s h b,w) → x.observe (Scheduler.report s h b w) = val

def infer [DecidableEq α] (x : Input α) (bound : Nat) (valid : ∀ cfg, Permission (x.source cfg) ∧ Safe (x.source cfg)) :
    Result (PLift (∀ cfg, ∃ val, Unique x cfg val)) := do
  let result ← find x bound bound x.initial {}
  return ⟨by
    intro cfg
    obtain ⟨val,seen⟩ := Applicable.start result.down cfg
    exact ⟨val,fun ran => seen (valid cfg).2 (Permission.path (valid cfg).1 ran) rfl⟩⟩

end ViveProofs.Concurrency.Communication.Service
