-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Compiler.Rendered.Callbacks.Binding
import Vive.C.Sync.Source.Comparison

/-! Compile, select and certify the cancellation handshake. A returned
    source schedule is reproducible through the actual public wrapper,
    private labels and conditional pthread launch. Checking the typed
    instruction segments also gives equality of the full observation
    sets and termination under fair source instruction priorities. -/
namespace ViveProofs.Protocols.Sync.IssuedJoin

open Vive
open Compiler.Rendered (Request)
open Compiler.Rendered.Callbacks (Product produce)
open C.Sync
open C.Sync.Native (Binding Decision invocation published bound program)
open Core.Reference (Slots)

structure Issued (files : Source.Files) (req : Request) (root text : String) where
  input : Core.Checked
  checked : Compiler.fromFiles files = .ok input
  product : Product req input root
  proc : Core.CheckedProc
  selected : product.program.findProc? root = some proc
  runtime : Runtime.Installed text
  binding : Binding product.program proc product.output.unit req.symbol (product.module_.symbol root)

def issue (files : Source.Files) (req : Request) (root text : String) :
    Core.Result (Issued files req root text) := do
  if runtime : Runtime.Installed text then
    match checked : Compiler.fromFiles files with
    | .error why => .error why
    | .ok input =>
      let g ← produce req input root
      match picked : g.program.findProc? root with
      | none => throw ("missing worker " ++ root)
      | some q =>
        let b ← Native.connect g.program q g.output.unit req.symbol (g.module_.symbol root)
        return ⟨input,checked,g,q,picked,runtime,b⟩
  else throw "expected the installed pthread and atomic operations"

namespace Issued
variable (s : Issued files req root text)
abbrev unit := s.product.output.unit
abbrev budget := bound (program s.unit)
abbrev config := s.binding.source.config
abbrev seed := s.binding.source.seed

def run (old : Option UInt64) (d : Decision h) (ss : List Joined.Side) :=
  invocation s.unit req.symbol s.budget text old true d ss

def Agrees (h k : Runtime.State) (ok : Bool) (slots : Slots) (old : Option UInt64) :=
  ∃ xs v, Scheduled.Records text h xs k ∧ Joined.Result s.config s.seed xs v ∧
    ok = v.isSome ∧ Core.Reference.Library.Prefix (Joined.output v) slots ∧ Runtime.Restored h k ∧
    ∃ (d : Decision h.words) (ss : List Joined.Side), s.run old d ss = some ⟨published old v,xs,k.words⟩

theorem realizes (ret : Runtime.Returned s.runtime e s.product.program opts s.proc policy #[none] m h ticks admit ok slots mem k)
    (old : Option UInt64) : s.Agrees h k ok slots old := by
  obtain ⟨xs,log,res,tag,slot,back⟩ := s.binding.source.exact_ ret
  obtain ⟨_,_,ledger⟩ := log
  obtain ⟨d,ss,done_⟩ := s.binding.realizes s.runtime.atom (Nat.le_refl s.budget) res ledger.history old
  refine ⟨xs,_,⟨_,by assumption,ledger⟩,res,tag,slot,back,d,ss,?_⟩
  rw [back.2]
  exact done_

theorem returns {d : Decision h} (out : s.run old d ss = some receipt) :
    ∃ v, Joined.Result s.config s.seed receipt.history v ∧ receipt = ⟨published old v,receipt.history,h⟩ :=
  s.binding.returns s.runtime.atom (Nat.le_refl s.budget) out

theorem fair (old : Option UInt64) (d : Decision h) (ticks : Nat → Joined.Side) (sched : Joined.Fair ticks) :
    ∃ k xs v, Joined.Result s.config s.seed xs v ∧
      s.run old d (Joined.selection ticks 0 k) = some ⟨published old v,xs,h⟩ :=
  s.binding.fair s.runtime.atom (Nat.le_refl s.budget) d ticks sched 0

theorem launched (free : Native.Fresh h x) :
    s.run old (.accepted x free true) ss =
      if Joined.after_ .entry ss = .done then
        some ⟨published old (some s.config.final_),Native.collected x s.config s.seed ss,h⟩
      else none := s.binding.launched s.runtime.atom (Nat.le_refl s.budget) x free


abbrev Instructions := C.Sync.Source.Checked s.product.program s.proc root s.config s.seed

def instructions : Core.Result s.Instructions := C.Sync.Source.select s.selected s.config s.seed

theorem equivalent (typed : s.Instructions) :
    C.Sync.Source.Behavior s.runtime s.product.program s.proc opts mem h value calls table ↔
      Native.Behavior s.unit req.symbol text before h.words value calls table :=
  typed.equivalent s.binding s.runtime

theorem source_fair (typed : s.Instructions) (alloc : C.Sync.Source.Admissible s.runtime e h s.seed)
    (fair_ : C.Sync.Source.Fair clock) :
    ∃ n val xs, Joined.Result s.config s.seed xs val ∧
      C.Sync.Source.Receipt s.runtime e s.product.program opts policy
        (Core.Reference.Interleaving.Execution.start s.proc #[none] banks) w h
        (Core.Reference.Interleaving.Segments.span clock 0 n) admit val xs h.words :=
  typed.fair s.binding.source.enabled alloc fair_

end Issued
end ViveProofs.Protocols.Sync.IssuedJoin
