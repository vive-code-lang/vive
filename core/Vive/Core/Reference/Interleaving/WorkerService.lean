-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.WorkerService.Stranded
import Vive.Core.Reference.Interleaving.WorkerService.Carriers
import Vive.Core.Reference.Interleaving.WorkerService.Locks
import Vive.Core.Reference.Provider.Shared.Accounting
import Vive.Core.Reference.Interleaving.Waiting.Certificate

/-! # Executable service evidence for a worker entry

    A profile identifies the provider obligations needed for
    service. The program may also admit a concrete run after
    which every scheduler choice selects a protocol wait. -/
namespace Vive.Core.Reference.Interleaving.WorkerService

inductive Profile where
  | direct
  | communicating
  | declared
  | shared
  | supplemented (names : List String)
  | delegated (names payloads : List String)
  | stranded (turns : Nat)
  deriving Repr, DecidableEq


inductive Conditions (worker : Entry p name) where
  | builtin (free : internal p worker.names) (enabled : Waiting.Certificate p worker.root)
  | provider (names : List String) (carry : Option Payloads) (cert : Effects.Control.Certificate p name (model names carry))
  | shared (locks : Locks.Certificate p name) (ports : Locks.covered p)
      (assets : worker.method ≠ .regular → Provider.Shared.covered p)

def Conditions.profile {worker : Entry p name} : Conditions worker → Profile
  | .builtin _ (.direct _) => .direct
  | .builtin _ (.network _) => .communicating
  | .provider [] none _ => .declared
  | .provider ns none _ => .supplemented ns
  | .provider ns (some data) _ => .delegated ns (data.map Prod.fst)
  | .shared .. => .shared

structure Plan (p : Checked) (name : String) where
  entry : Entry p name
  conditions : Conditions entry

def Plan.intrinsic (p : Plan graph name) :=
  p.conditions matches .builtin ..

inductive Verdict (p : Checked) (name : String) where
  | service (plan : Plan p name)
  | deadlock (run : Stranded p name)

def Verdict.profile : Verdict p name → Profile
  | .service c => c.conditions.profile
  | .deadlock h => .stranded h.turns

private def missing (p : Checked) :=
  (p.procs.filterMap fun q => if q.decl.nativeLeaf.isSome && q.decl.providerEffect.isNone then some q.decl.sourceName else none).eraseDups

private def providers (worker : Entry p name) : Result (Conditions worker) := do
  if let .ok c := Effects.Control.certify p name then return .provider [] none c
  if let .ok locks := Locks.check p name then
    if ports : Locks.covered p then
      if assets : worker.method ≠ .regular → Provider.Shared.covered p then return .shared locks ports assets
  let names := missing p
  let base := supplemental names
  if !names.isEmpty then
    if let .ok c := Effects.Control.certify p name base then return .provider names none c
  let hints := agreeing (← candidates p name base)
  let cert ← Effects.Control.certify p name (carrying base hints)
  return .provider names (some hints) cert

def classify (worker : Entry p name) : Result (Verdict p name) := do
  if free : internal p worker.names then
    match Waiting.certify p worker.root with
    | .ok c => return .service ⟨worker,.builtin free c⟩
    | .error why =>
      if let some frozen := strand? worker then return .deadlock frozen
      throw why
  return .service ⟨worker,← providers worker⟩

def certify (p : Checked) (name : String) : Result (Verdict p name) := do
  classify (← entry (Bridge.declarations p) p name)

end Vive.Core.Reference.Interleaving.WorkerService
