-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Enumeration.Tree
import ViveProofs.Scheduling.Admission.Dynamic.History.Caller

namespace ViveProofs.Scheduling.Admission.Dynamic.Enumeration
open Vive.Core Reference

open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet resolveFiles resolveText emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)
open ViveProofs.Expressions
open Interleaving
variable {α : Type} [Origin α] {src : Result α} {d : Hosted.Driver σ}
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program)
open Dynamic.History (Supplied pack votes)


abbrev Output := Option Packet × Memory

private def extract : Option (β × Option Packet × Memory × List Bool) → Option Output
  | some (_,v,m,[]) => some (v,m)
  | _ => none

private theorem extracted : extract x = some (v,m) ↔ ∃ tr, x = some (tr,v,m,[]) := by
  cases x with
  | none => simp [extract]
  | some result_ =>
    obtain ⟨trace,packet,mem,tail⟩ := result_
    cases tail <;> simp [extract]

def probe (src : Result α) (name : String) (pol : RunPolicy) (xs : Actuals) (m : Memory) (fuel : Nat) (choices : List Bool) :=
  extract (History.evaluate src name pol xs m choices fuel)

/-- Evaluate the finite tree of dynamically issued grants.
    A single probe budget bounds the lexical evaluation and
    the number of decisions in a branch. -/
def collect (src : Result α) (name : String) (pol : RunPolicy) (xs : Actuals) (m : Memory) (fuel : Nat) :=
  scan (probe src name pol xs m fuel) fuel []

def Complete (src : Result α) (name : String) (pol : RunPolicy) (xs : Actuals) (m : Memory) :=
  ∃ fuel rows, collect src name pol xs m fuel = some rows

def Returns (src : Result α) (name : String) (pol : RunPolicy) (xs : Actuals) (m : Memory) (choices : List Bool) :=
  ∃ v n, Supplied src name pol xs m choices v n

theorem witnessed (h : probe src name pol xs m fuel choices = some (v,n)) : Supplied src name pol xs m choices v n :=
  History.evaluated_iff.mp ⟨fuel,extracted.mp h⟩

theorem Returns.stable (h : Returns src name pol xs m choices) : Stable (probe src name pol xs m) choices := by
  obtain ⟨v,n,known⟩ := h
  obtain ⟨fuel,log,actual⟩ := History.evaluated_iff.mpr known
  cases src with
  | error _ => cases actual
  | ok f =>
    obtain ⟨k,limit⟩ := (Vive.Compiler.Correspondence.Lexical.Borrowed.Program.sound actual).enough
    exact ⟨k,fun i bound => Option.isSome_iff_exists.mpr ⟨(v,n),extracted.mpr ⟨log,limit i bound⟩⟩⟩

theorem choice_iff : Produced src name pol xs m b v n rest ↔
    ∃ values, b = pack values rest ∧ Supplied src name pol xs m values v n := by
  constructor
  · rintro ⟨_,ready,run⟩
    obtain ⟨ys,match_,s⟩ := History.produced_iff.mp run
    exact ⟨_,match_,ys,rfl,_,ready,s⟩
  · rintro ⟨_,same,ys,eq,_,f,seen_⟩
    exact ⟨_,f,History.produced_iff.mpr ⟨ys,eq ▸ same,seen_⟩⟩

theorem unique (a : Produced src name pol xs m bits v n r) (b : Produced src name pol xs m bits w u t) :
    v = w ∧ n = u ∧ r = t := by
  obtain ⟨_,rfl,h⟩ := a
  obtain ⟨_,f,g⟩ := b
  cases f
  obtain ⟨same,eq⟩ := (History.dynamic_iff.mp h).unique (History.dynamic_iff.mp g)
  exact ⟨same,Prod.mk.inj eq⟩

theorem settled_iff :
    (∀ b, Terminates src name pol xs m b) ↔ Covers (Returns src name pol xs m) [] := by
  rw [compact]
  constructor
  · intro all b
    obtain ⟨_,_,r,done⟩ := all b
    obtain ⟨values,eq,actual⟩ := choice_iff.mp done
    exact ⟨values,r,eq,_,_,actual⟩
  · intro all b
    obtain ⟨values,r,eq,v,n,done⟩ := all b
    exact ⟨v,n,r,choice_iff.mpr ⟨values,eq,done⟩⟩

end ViveProofs.Scheduling.Admission.Dynamic.Enumeration
