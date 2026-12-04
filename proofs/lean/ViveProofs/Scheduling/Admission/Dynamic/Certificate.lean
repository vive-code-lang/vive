-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Results
import ViveProofs.Scheduling.Admission.Files

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet resolveFiles resolveText emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)
open ViveProofs.Expressions
open Interleaving
variable {α : Type} [Origin α] {src : Result α} {d : Hosted.Driver σ}

/-- Certify an original source and the graph selected from its
    compilation. Conditional grants may recur at any position. -/
structure Certificate (src : Result α) (compiled : Result Checked) (name target : String) (nominal := false)
    extends Views.Preparation src compiled target where
  workers : Workers (Origin.program front) graph name target nominal
  one : single graph

def certify (src : Result α) (compiled : Result Checked) (name target : String) (nominal := false) :
    Result (Certificate src compiled name target nominal) := do
  let c ← Views.Preparation.read src compiled target
  let (reader,symbol) ← Origin.reader c.front c.input c.names
  let seq ← prepare reader c.graph symbol name target nominal
  let family ← workers seq
  if h : single c.graph then return ⟨c,family,h⟩
  throw "both dispatch arms can issue task requests"

abbrev Text (text name : String) (target := name) (nominal := false) :=
  Certificate (resolveText text) (Vive.Compiler.fromSource text) name target nominal

abbrev Files (files : Vive.Source.Files) (name : String) (target := name) (nominal := false) :=
  Certificate (resolveFiles files) (Vive.Compiler.fromFiles files) name target nominal

def certifyText (text name : String) (target := name) (nominal := false) : Result (Text text name target nominal) :=
  certify (resolveText text) (Vive.Compiler.fromSource text) name target nominal

def certifyFiles (files : Vive.Source.Files) (name : String) (target := name) (nominal := false) : Result (Files files name target nominal) :=
  certify (resolveFiles files) (Vive.Compiler.fromFiles files) name target nominal

def Produced (src : Result α) (name : String) (policy : RunPolicy) (xs : Actuals)
    (m : Memory) (b : Bits) (v : Option Packet) (n : Memory) (r : Bits) :=
  ∃ f, src = .ok f ∧ (source (Origin.program f) policy).produces name xs (m,b) v (n,r)

def Produces (src : Result α) (name : String) (policy : RunPolicy) (xs : Actuals) (m : Memory) (v : Option Packet) (n : Memory) :=
  ∃ b r, Produced src name policy xs m b v n r

namespace Certificate
variable (c : Certificate src compiled name target nominal)

abbrev proc := c.workers.proc
abbrev assumptions := c.workers.assumptions
abbrev unrestricted := c.workers.unrestricted
abbrev engine (d : Hosted.Driver σ) := c.workers.engine d

theorem any_memory (c : Certificate src compiled name target) (free : c.unrestricted) : c.assumptions xs m :=
  ⟨(by intro bad; cases bad),c.workers.any_memory free⟩

theorem produced : Produced src name policy xs m b v n r ↔ (source (Origin.program c.front) policy).produces name xs (m,b) v (n,r) := by
  simp [Produced,c.resolved]

theorem actual : HostResult compiled target policy d cfg host xs m v n ↔ ∃ vote, Runs c.graph c.proc policy d cfg host vote xs m v n := by
  have sel : c.input.prepareRoots target = .ok (c.graph,c.names) := c.selected
  simp [-Checked.findProc?_eq,HostResult,c.built,sel,c.workers.selected,Certificate.proc]

/-- Exact packet and final memory over every discretionary
    admission decision and every interleaving of the actual host. -/
theorem results (ok : c.assumptions xs m) :
    Produces src name policy xs m v n ↔ HostResult compiled target policy d cfg host xs m v n := by
  simp only [Produces,c.produced,c.actual]
  exact c.workers.outcomes ok c.one

theorem exact_iff (ok : c.assumptions xs m) :
    Produced src name policy xs m b v n r ↔ aligned c.proc xs ∧ ∃ k slots,
      (c.engine d cfg policy h xs m).Exact b k (.returned v.isSome slots) n r ∧
        emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots :=
  c.produced.trans (c.workers.exact_iff ok c.one)

end Certificate

end ViveProofs.Scheduling.Admission.Dynamic
