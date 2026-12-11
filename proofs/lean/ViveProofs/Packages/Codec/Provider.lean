-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Machine
import ViveProofs.Surface.Traces

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson)
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

open Reference Reference.Machine
namespace Execution
variable {σ : Type} {o : Provider.Oracle σ} {ks : List Continuation} {host s t : σ}

private theorem pull_result {α β : Type} {x : Result α} {f : α → β} {v : β} (ok : x.map f = .ok v) :
    ∃ u, x = .ok u ∧ v = f u := by cases x <;> cases ok; exact ⟨_,rfl,rfl⟩

theorem step_iff : Provider.Step (graph p) policy o (current f) (ks.map saved) m s y t ↔
    ∃ x, Provider.Step p policy o f ks m s x t ∧ y = next x := by
  constructor
  · intro run
    cases run with
    | ordinary h =>
      rw [advance_image] at h
      obtain ⟨u,ok,rfl⟩ := pull_result h
      exact ⟨_,.ordinary ok,rfl⟩
    | foreign req =>
      cases req with
      | dispatch at_ prepared found native seen =>
        rw [lookup] at found
        obtain ⟨q,hit,rfl⟩ := pull_result found
        exact ⟨_,.foreign (.dispatch at_ prepared hit native seen),rfl⟩
  · rintro ⟨x,run,rfl⟩
    cases run with
    | ordinary h =>
      apply Provider.Step.ordinary
      rw [advance_image,h]; rfl
    | foreign req =>
      cases req with
      | dispatch at_ prepared found native seen =>
        have move {n : String} {q} (eq : findProc p n = .ok q) : findProc (graph p) n = .ok (worker q) := by
          rw [lookup,eq];rfl
        exact .foreign (.dispatch at_ prepared (move found) native seen)

private theorem push_run (run : Provider.Execution p policy o f ks m host out after final) :
    Provider.Execution (graph p) policy o (current f) (ks.map saved) m host out after final := by
  induction run with
  | stop first => exact .stop (step_iff.mpr ⟨_,first,rfl⟩)
  | next first tail ih => exact .next (step_iff.mpr ⟨_,first,rfl⟩) ih

private theorem pull_run (run : Provider.Execution (graph p) policy o g ls m host out after final)
    (fr : g = current f) (st : ls = ks.map saved) : Provider.Execution p policy o f ks m host out after final := by
  induction run generalizing f ks with
  | stop first =>
    rw [fr,st] at first
    obtain ⟨u,ok,move⟩ := step_iff.mp first
    cases u <;> cases move
    exact .stop ok
  | next first tail ih =>
    rw [fr,st] at first
    obtain ⟨u,ok,move⟩ := step_iff.mp first
    cases u <;> cases move
    exact .next ok (ih rfl rfl)

theorem execution_iff : Provider.Execution (graph p) policy o (current f) (ks.map saved) m host out after final ↔
    Provider.Execution p policy o f ks m host out after final := ⟨fun run => pull_run run rfl rfl,push_run⟩

end Execution

open Surface (Traces Path snapshot record)
namespace Execution
variable {σ : Type} {o : Provider.Oracle σ} {host final : σ}

theorem observed (x : Next) : snapshot (next x) = snapshot x := by
  cases x <;> simp only [next,snapshot,List.map_map] <;> rfl

private theorem event (i : Option Instr) (x : Next) (s : σ) (trace : List (Surface.Event σ)) :
    record i (next x) s trace = record i x s trace := by
  simp only [record,observed]

theorem push (run : Path p policy o x host trace out final) :
    Path (graph p) policy o (next x) host trace (next out) final := by
  induction run with
  | nil => exact .nil
  | step first tail ih =>
    have tr := Path.step (step_iff.mpr ⟨_,first,rfl⟩) ih
    rw [site,event] at tr
    exact tr

theorem pull (run : Path (graph p) policy o start host trace out final) (origin : start = next x) :
    ∃ y, Path p policy o x host trace y final ∧ out = next y := by
  induction run generalizing x with
  | nil => exact ⟨_,.nil,origin⟩
  | step first tail ih =>
    cases x <;> cases origin
    obtain ⟨v,moved,match_⟩ := step_iff.mp first
    obtain ⟨y,rest,eq⟩ := ih match_
    refine ⟨y,?_,eq⟩
    rw [site,match_,event]
    exact .step moved rest

theorem traces_iff : Traces (graph p) root policy o args m host trace after final ↔
    Traces p root policy o args m host trace after final := by
  constructor
  · rintro ⟨q,x,hit,run,obs⟩
    rw [declarations] at hit
    cases found : p.findProc? root <;> rw [found] at hit
    · contradiction
    rename_i r
    cases hit
    obtain ⟨y,path,rfl⟩ := pull run (x := .next (frame r args) [] m) rfl
    exact ⟨r,y,found,path,(observed y).symm.trans obs⟩
  · rintro ⟨q,x,hit,run,obs⟩
    refine ⟨worker q,next x,?_,push run,(observed x).trans obs⟩
    rw [declarations,hit]; rfl

open Vive.Compiler.Package (link)
/-- Linking the immediately issued images or reading each one through
    the archive codec admits precisely the same observable prefixes
    for every entry and provider oracle. -/
theorem package_traces :
    (∃ q, (reopen us >>= link) = .ok q ∧ Traces q root policy o args m host trace after final) ↔
    (∃ p, link us = .ok p ∧ Traces p root policy o args m host trace after final) := by
  rw [reopened_link]
  cases link us with
  | error => simp [Except.map]
  | ok p => simpa [Except.map] using (traces_iff (p:=p))

end Execution

end ViveProofs.Packages.Codec
