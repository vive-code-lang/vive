-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Relocation.Parameters
import Vive.Compiler.Correspondence.Lexical.Borrowed.Evaluator

namespace ViveProofs.Scheduling.Lexical.Host.Relocation
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open Borrowed (Handler drive runBody Observation Channel)
open Borrowed.Program (Driver)

def finish (x : Map) (v : α × Memory) := (v.1,x.mem v.2)

def observation (x : Map) (o : List Event × α × Memory) := (o.1,finish x o.2)

variable (x : Map)

private def moves (a b : Handler) := ∀ req args m, b req args (x.mem m) = (a req args m).map (finish x)

private theorem drives (h : moves x a b) (work : Computation α) (m : Memory) :
    drive b (x.mem m) work = (drive a m work).map (observation x) := by
  induction work generalizing m with
  | done | early => rfl
  | ask key args next ih =>
    simp only [drive,h key args m]
    cases a key args m with
    | none => rfl
    | some out =>
      obtain ⟨v,world⟩ := out
      simp only [Option.map,finish,bind,Option.some_bind,ih]
      cases drive a world (next v) <;> rfl

private theorem body (h : moves x a b) (f : Procedure) (n : Nat) (args : Packet) (m : Memory) :
    runBody f n b args (x.mem m) = (runBody f n a args m).map (observation x) := by
  unfold runBody
  rw [drives x h]
  rcases drive a m (f.runner.task n args) with _|⟨_,_|(_|(_|_|_)),_⟩ <;> rfl

def relocates (next : Driver) := ∀ k args m,
  next k (args.map (actual x.index)) (x.mem m) = (next k args m).map (observation x)

private theorem responds {p : Borrowed.Program} (h : relocates x next) :
    moves x (p.responder next d ctx) (p.responder next d (roots x.index ctx)) := by
  intro req args m
  cases req with
  | foreign f => rfl
  | launch g n => rfl
  | access name op =>
    by_cases valid : d.decl.params.access name op <;> simp [Borrowed.Program.responder,valid]
    cases hw : ctx name <;> simp [roots,hw,apply,finish,Prod.map]
  | procedure n ls =>
    cases res : d.resolve n <;> simp [Borrowed.Program.responder,res]
    rename_i key
    cases hit : p key <;> simp [hit]
    rename_i fn
    by_cases valid : d.decl.params.lends fn.decl.params ls <;> simp [valid]
    simp only [supply]
    cases g : fn.decl.params.supply ctx ls args with
    | none => rfl
    | some xs =>
      simp only [Option.map,bind,Option.some_bind,Function.comp_apply,h key xs m]
      cases next key xs m <;> rfl

/-- Relocation preserves the exact lexical events, result, and
    evaluation budget. The final store follows the same relocation
    as the initial store. -/
theorem evaluates (p : Borrowed.Program) (n : Nat) : relocates x (p.evaluate n) := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro key xs m
    cases a : p key <;> simp [Borrowed.Program.evaluate,a]
    rename_i f
    rw [read]
    cases f.decl.params.read xs with
    | none => rfl
    | some pair =>
      obtain ⟨ws,env⟩ := pair
      exact body x (responds x ih) _ _ _ _

end ViveProofs.Scheduling.Lexical.Host.Relocation
