-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Virtual
import Vive.Compiler.Correspondence.Lexical.SmallStep.Validation

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (Packet resultWidth HostFrame)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals)
open Vive.Compiler.Correspondence.Lexical
open Vive.Compiler.Correspondence.Lexical.Task (answer)

/-- The admission service consumes a bit on every lexical
    request, including a refusal from the enclosing policy. -/
def supply (policy : RunPolicy) : HostFrame.ProviderFn Bits :=
  fun _ _ m b => some (⟨policy.admitParallel && b 0,#[],m⟩,b.tail)

abbrev oracle (policy : RunPolicy) := HostFrame.oracle (supply policy)
abbrev channel (policy : RunPolicy) := Borrowed.Channel.host false (oracle policy) (some Virtual.marker)

def source (src : Borrowed.Program) (policy : RunPolicy) : Borrowed.Program (channel policy) :=
  (src.serial policy).on (channel policy)

/-- This source model uses the original lexical declarations.
    Its only effect at a launch is to consume the next choice. -/
theorem grant_iff {b r : Bits} : (source p policy).reply calls fn env ⟨.launch g name,args,v⟩ (m,b) (n,r) ↔
    v = answer (policy.admitParallel && b 0) ∧ n = m ∧ r = b.tail := by
  simp only [Borrowed.Program.reply,channel,Borrowed.Channel.host,Launch.provider,oracle,HostFrame.oracle,supply,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨rfl,rfl⟩,v,h⟩
    exact ⟨v,h,rfl⟩
  · rintro ⟨v,h,rfl⟩
    exact ⟨_,⟨rfl,rfl⟩,v,h⟩

theorem responsive (p : Checked) : Vive.Compiler.Correspondence.Lexical.Launch.Responsive (oracle policy) (some (Virtual.symbol p)) := by
  intro _ _ _ _
  exact ⟨_,_,rfl⟩

structure Sequential (src : Borrowed.Program) (p : Checked) (name target : String) (nominal := false) (enabled := false) where
  proc : CheckedProc
  selected : p.findProc? target = some proc
  lexical : Borrowed.Certificate src (Virtual.graph p) name target [] enabled nominal .packet (some (Virtual.symbol p))
  hidden : lexical.reserved = some (Virtual.symbol p)

def prepare {src : Borrowed.Program} (reader : Verifier src) (p : Checked) (symbol : String → String)
    (name target : String) (nominal := false) (enabled := false) : Result (Sequential src p name target nominal enabled) := do
  match sel : p.findProc? target with
  | none => throw s!"missing selected worker '{target}'"
  | some proc =>
    let ⟨lexical,hidden⟩ ← Borrowed.verifyWith (some (Virtual.symbol p)) reader (Virtual.graph p) symbol name target (nominal := nominal) (enabled := enabled) (arbiter := some (Virtual.symbol p))
    return ⟨proc,sel,lexical,hidden⟩

namespace Sequential
variable (s : Sequential src p name target nominal enabled)

theorem worker : s.lexical.entry.proc = Virtual.worker p s.proc :=
  Option.some.inj (s.lexical.selected.symm.trans (Virtual.selected s.selected))

def valid (xs : Actuals) := nominal → s.lexical.entry.defn.decl.accepts xs

theorem fits (ok : s.valid xs) : s.lexical.entry.profile.accepts xs := by
  cases nominal
  · exact Borrowed.allowed
  · exact Borrowed.Declaration.accepts_iff.mpr (ok rfl)

private theorem available (p : Checked) :
    Vive.Compiler.Correspondence.Lexical.Launch.supplies (Virtual.graph p) (some (Virtual.symbol p))
      (false → HostFrame.conforms (Virtual.graph p) (oracle policy)) :=
  ⟨⟨_,Virtual.active p,rfl⟩,by simp⟩

variable (s : Sequential src p name target nominal)

theorem produces_iff (ok : s.valid xs) :
    (source src policy).produces name xs before_ v stop ↔
      Borrowed.executes (Virtual.graph p) (Virtual.worker p s.proc) policy (oracle policy) xs before_ v stop := by
  rw [←s.worker]
  exact (s.lexical.entry.serial policy).allowed_iff (s.lexical.closed.serial policy) (available p) rfl (s.fits ok)

theorem evaluate_iff (ok : s.valid xs) :
    (∃ fuel log, (source src policy).evaluate fuel name xs before_ = some (log,v,stop)) ↔
      Borrowed.executes (Virtual.graph p) (Virtual.worker p s.proc) policy (oracle policy) xs before_ v stop :=
  Borrowed.Program.evaluate_iff.symm.trans (s.produces_iff ok)

theorem observes (ok : s.valid xs) (fit : Borrowed.aligned s.proc xs)
    (run : Provider.Execution (Virtual.graph p) policy (oracle policy)
      (Borrowed.start (Virtual.worker p s.proc) xs (resultWidth (Virtual.worker p s.proc))) [] m b tag n r) :
    ∃ v, (source src policy).produces name xs (m,b) v (n,r) := by
  let mem := s.lexical.entry
  have align : Borrowed.aligned mem.proc xs := by unfold mem; rw [s.worker]; exact fit
  rw [←s.worker,s.lexical.entry.valid.abi.width] at run
  obtain ⟨v,_,produced,_⟩ := (mem.serial policy).host_backward (s.lexical.closed.serial policy) (available p) rfl (s.fits ok) align run
  exact ⟨v,produced⟩

theorem ready (inputs : Borrowed.aligned s.proc xs) (ok : s.valid xs) : SmallStep.Ready (source src policy) name xs before_ := by
  have align : Borrowed.aligned s.lexical.entry.proc xs := by rw [s.worker]; exact inputs
  intro _ _ path
  exact SmallStep.controlled_ready s.lexical ⟨align,ok⟩ (available p) (by simp) (responsive p) path

end Sequential

end ViveProofs.Scheduling.Admission.Dynamic
