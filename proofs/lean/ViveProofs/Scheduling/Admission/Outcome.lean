-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Replay
import ViveProofs.Scheduling.Admission.Check

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Lexical (Packet emitted resultWidth Denials)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned Formals)
open Vive.Compiler.Correspondence.Tasks.History (Recorded)
open Vive.Compiler.Correspondence.Scheduling (driven)
open ViveProofs.Expressions
open Interleaving

variable {c : Translation src compiled root target nominal selection} {mask : Mask} {driver : Hosted.Driver σ}

def boot (c : Translation src compiled root target nominal selection) (args : Actuals) (mem : Memory) :=
  let q := c.lexical.entry.proc
  Runnable.boot q (Lexical.arguments q args) mem

def Produced (src : Result α) (name : String) (policy : RunPolicy) (declined : Denials)
    (xs : Actuals) (mem : Memory) (answer : Option Packet) (final : Memory) :=
  ∃ program, src.map Origin.program = .ok program ∧
    (program.serial policy declined).produces name xs mem answer final

def Answer (c : Translation src compiled root target nominal selection) (declined : Denials) (policy : RunPolicy)
    (xs : Actuals) (mem : Memory) (stop : Machine.Stop) (final : Memory) :=
  ∃ v slots, Produced src root policy declined xs mem v final ∧ stop = .returned v.isSome slots ∧
    emitted xs.length (resultWidth c.lexical.entry.proc) v slots ∧ returned xs slots

private theorem packet (cert : Instance c keys mask) (align : aligned c.lexical.entry.proc xs)
    (ok : cert.assumptions xs mem)
    (run : (Lexical.entry (mask.graph c.graph) cert.proc cfg policy xs mem).run ticks = .ok (.returned stop hs bs,w)) :
    Answer c keys policy xs mem stop w.memory := by
  have fits : aligned cert.proc xs := by simpa [Instance.worker cert] using align
  obtain ⟨v,slots,answer,ret,fields,views⟩ := cert.backward (cert.accepts fits ok) fits run
  refine ⟨v,slots,⟨_,c.original,answer⟩,ret,?_,views⟩
  let m := cert.lexical.entry
  obtain ⟨⟨_,_⟩,args⟩ := Option.isSome_iff_exists.mp (m.valid.carriers.aligned.mpr fits)
  have count : xs.length = m.profile.arity := (Formals.given args).count
  have width : resultWidth c.lexical.entry.proc = m.profile.result.width := by
    rw [←Mask.width mask,←Instance.worker cert]
    exact m.valid.abi.width
  rw [count,width]
  exact fields.1

theorem Instance.prepared (cert : Instance c keys mask) :
    (Lexical.entry (mask.graph c.graph) cert.proc cfg policy xs mem).run ticks =
      Schedule.run (mask.graph c.graph) cfg policy (mask.task (boot c xs mem).1) (boot c xs mem).2 ticks := by
  unfold Lexical.entry ViveProofs.Concurrency.Interference.Source.entry ViveProofs.Concurrency.Interference.Source.run
  rw [Instance.worker cert]
  simp only [Lexical.arguments,Mask.width,Mask.boot]
  rfl

/-- For any mask reproducing the visits that actually took place,
    the original source computes the observed packet under its
    matched lexical admission policy. Memory agrees even for the
    writes that precede a later admission denial. -/
theorem Instance.observed (cert : Instance c keys mask) (align : aligned c.lexical.entry.proc xs)
    (ok : cert.assumptions xs mem)
    (run : Recorded (driven driver c.graph cfg policy vote) Prod.fst
      (boot c xs mem).1 ((boot c xs mem).2,host) ticks log (.returned stop hs bs) (w,last))
    (same : mask.agrees policy log) : Answer c keys policy xs mem stop w.memory ∧ last = host := by
  obtain ⟨ran,held⟩ := Mask.replay (mask.closed cert.parallel.closed) run same
  refine ⟨packet (cfg := cfg) (ticks := ticks) (hs := hs) (bs := bs) cert align ok ?_,held⟩
  rw [Instance.prepared cert]
  exact ran

end ViveProofs.Scheduling.Admission
