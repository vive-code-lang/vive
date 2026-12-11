-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Check
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Check
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Check
import Vive.Core.Declarations.Linked
import Vive.Core.Reference.Interleaving.Unwind
import Vive.Core.Reference.Interleaving.Runnable.Reader

/-! # Selecting the typed worker entry

    A worker uses ordinary storage or an arena with a verified
    account of linear or scoped destination tickets. The same
    certificate drives the public report and specification. -/
namespace Vive.Core.Reference.Interleaving.WorkerService

inductive Method where
  | regular
  | linear
  | reserved
  deriving DecidableEq, Repr

inductive Family (src : Program) (p : Checked) (name : String) : CheckedProc → List String → Method → Prop where
  | ordinary (scope : Hosted.Unwind src p name) (run : Runnable.Certificate src p scope.proc scope.frame.names) :
      Family src p name scope.proc scope.frame.names .regular
  | linear (scope : Ownership.Arena.Certificate src p name) (law : Ownership.Arena.Linear.Certificate scope)
      (run : Runnable.Certificate src p scope.root scope.names) :
      Family src p name scope.root scope.names .linear
  | reserved (scope : Ownership.Arena.Certificate src p name) (law : Ownership.Arena.Scoped.Certificate scope)
      (run : Runnable.Certificate src p scope.root scope.names) :
      Family src p name scope.root scope.names .reserved

structure Entry (p : Checked) (name : String) (src : Program := p.declarations) where
  root : CheckedProc
  resolved : p.findProc? name = some root
  names : List String
  method : Method
  family : Family src p name root names method

private def ordinary? (src : Program) (p : Checked) (name : String) (auth : Authority.Plan p) : Result (Entry p name src) := do
  let frame ← (FrameOccupancy.Composition.certifySupplied src p name).mapError reprStr
  let scope ← (Hosted.unwind frame).mapError reprStr
  let run ← (Runnable.certify src p name scope.proc scope.frame.names scope.resolved auth).mapError reprStr
  return ⟨_,scope.resolved,_,_,.ordinary scope run⟩

def entry (src : Program) (p : Checked) (name : String) : Result (Entry p name src) := do
  let auth ← (Authority.certify p).mapError reprStr
  if let .ok regular := ordinary? src p name auth then return regular
  let arena ← Ownership.Arena.certify src p name
  let run ← (Runnable.certify src p name arena.root arena.names arena.resolved auth).mapError reprStr
  if let .ok law := Ownership.Arena.Linear.certify arena then return ⟨_,arena.resolved,_,_,.linear arena law run⟩
  let law ← Ownership.Arena.Scoped.certify arena
  return ⟨_,arena.resolved,_,_,.reserved arena law run⟩

theorem Entry.runnable (c : Entry p name src) : Nonempty (Runnable.Certificate src p c.root c.names) := by
  obtain ⟨_,_,_,_,family⟩ := c
  cases family <;> exact ⟨by assumption⟩

def internal (p : Checked) (names : List String) :=
  names.all fun name => (p.findProc? name).all fun q => q.decl.nativeLeaf.isNone

end Vive.Core.Reference.Interleaving.WorkerService
