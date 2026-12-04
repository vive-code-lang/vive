-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Visit
import Vive.Core.Reference.Interleaving.Host

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}

/-- A fresh bit for each conditional launch. Its position depends
    on the requests issued, independently of scheduler turns. -/
abbrev Bits := Nat → Bool

abbrev timed (f : Bits) := fun i (_ : Activation) => f i

def Bits.push (b : Bits) (v : Bool) : Bits
  | 0 => v
  | i+1 => b i

def Bits.tail (b : Bits) : Bits := fun i => b (i+1)
def Bits.next (b : Bits) (query : Bool) := if query then b.tail else b

def request (f : Machine.Frame) := (f.proc.code[f.pc]? matches some (.step .joinStart ..)) && !f.proc.decl.body[f.pc]!.totalFork

def asked (i : Nat) (task : Task) := (pick i task).any (request ∘ Activation.frame)

abbrev take (d : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (i : Nat)
    (s : World × σ) (t : Task) (b : Bits) := Hosted.step d p cfg policy i s t (fun _ => b 0)

/-- A chronological run of the actual host with a bit stream
    consumed precisely at discretionary launches. -/
inductive Script (d : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (policy : RunPolicy) :
    Task → World × σ → Bits → List Nat → Task → World × σ → Bits → Prop where
  | nil : Script d p cfg policy t s bits [] t s bits
  | cons (step : take d p cfg policy i s t bits = .ok (u,v))
      (tail : Script d p cfg policy u v (bits.next (asked i t)) ticks last end_ rest) :
    Script d p cfg policy t s bits (i::ticks) last end_ rest

theorem Script.append (start : Script d p cfg policy t s a xs u v b) (more : Script d p cfg policy u v b ys last end_ rest) :
    Script d p cfg policy t s a (xs ++ ys) last end_ rest := by
  induction start with
  | nil => exact more
  | cons step _ ih => exact .cons step (ih more)

theorem Script.unique (s : Script d p cfg policy t w b xs u v r) (q : Script d p cfg policy t w b xs task state rest) :
    (u,v,r) = (task,state,rest) := by
  induction s generalizing task state rest with
  | nil => cases q; rfl
  | cons step _ ih =>
    cases q with
    | cons other tail => cases step.symm.trans other; exact ih tail

private theorem same {f g : Activation → Bool} (eq : request a.frame → f a = g a) :
    Hosted.select d p cfg policy f a x = Hosted.select d p cfg policy g a x := by
  have cond (v : Activation → Bool) : Hosted.select d p cfg policy v a x =
      if request a.frame && !v a then
        (Scheduler.active p cfg {policy with admitParallel := false} a x.1).map (fun r => (r.1,r.2,x.2))
      else Hosted.advance d p cfg policy a x := rfl
  simp only [cond]
  cases h : request a.frame
  · rfl
  · rw [eq h]

/-- A visit observes the choice of the active conditional gate
    selected by the low bits of its timestamp. -/
theorem select_iff (eq : ∀ a, pick i t = some a → request a.frame → f a = g a) :
    Hosted.step d p cfg policy i s t f = Hosted.step d p cfg policy i s t g :=
  (Route.self i t).visit fun a hit => same (eq a hit)

def record (i : Nat) (t : Task) (f : Activation → Bool) (tail : Bits) :=
  if asked i t then tail.push ((pick i t).any f) else tail

@[simp] theorem consumed : (record i t f tail).next (asked i t) = tail := by
  unfold record Bits.next
  cases asked i t <;> rfl

theorem recorded : take d p cfg policy i s t (record i t f tail) = Hosted.step d p cfg policy i s t f := by
  apply select_iff
  intro a picked conditional
  simp [record,asked,picked,conditional,Bits.push]

/-- Extract a finite prefix of choices from an actual policy.
    The unused suffix of the stream is arbitrary. -/
theorem scripted (run : Hosted.run d p cfg policy t s ticks vote = .ok (u,v)) (rest : Bits) :
    ∃ bits, Script d p cfg policy t s bits ticks u v rest := by
  induction ticks generalizing t s with
  | nil => cases run; exact ⟨rest,.nil⟩
  | cons i xs ih =>
    obtain ⟨⟨x,y⟩,one,more⟩ := Result.bind_ok run
    obtain ⟨q,tail⟩ := ih more
    exact ⟨record i t (vote i) q,.cons (recorded.trans one) (by rw [consumed]; exact tail)⟩

end ViveProofs.Scheduling.Admission.Dynamic
