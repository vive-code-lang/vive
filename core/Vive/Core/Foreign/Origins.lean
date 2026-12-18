-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Core.Foreign.Grants

/-! Check host grants on the selected graph before native emission. -/
namespace Vive.Core

namespace NativeOrigins

/-- Report the first missing grant, in declaration order. -/
@[specialize] def check (items : List α) (missing : α → Option String) : Result Unit :=
  match items with
  | [] => .ok ()
  | x :: xs =>
    match missing x with
    | some why => .error why
    | none => check xs missing

theorem check_iff (items : List α) (missing : α → Option String) :
    check items missing = .ok () ↔ ∀ x ∈ items, missing x = none := by
  induction items with
  | nil => simp [check]
  | cons x xs ih => cases h : missing x <;> simp [check, h, ih]

@[inline] def foreign? (granted : String → Bool) (q : CheckedProc) : Option String :=
  q.decl.foreignSymbol.bind fun symbol =>
    if granted q.decl.origin then none else
      some s!"foreign symbol '{symbol}' requires host trust for declaring module '{q.decl.origin}'"

@[inline] def storage? (granted : String → Bool) : Record × StorageProvider → Option String
  | (r, a) => if a.callee?.isSome || granted r.origin then none else
      some s!"{a.description} requires --trust-foreign-module for '{r.origin}'"

@[inline] def leaf? (granted : String → Bool) (q : CheckedProc) : Option String :=
  let require := fun reason => (q.providerGrants.find? (!granted ·)).map reason
  match q.decl.nativeLeaf with
  | some (.linked _) => require fun missing =>
    s!"linked procedure '{q.decl.sourceName}' requires host grant '{missing}'"
  | some (.assembly _) => require fun _ =>
    s!"assembly leaf '{q.decl.sourceName}' requires --trust-asm-module for '{q.decl.origin}'"
  | some (.region ..) => require fun _ =>
    s!"native region '{q.decl.sourceName}' requires --trust-region-module for '{q.decl.origin}'"
  | some (.ambient _) => require fun _ =>
    s!"ambient floating instruction '{q.decl.sourceName}' requires --trust-foreign-module for '{q.decl.origin}'"
  | some (.external _) | some (.indirect _) | none => none

/-- Many workers can share a grant. A single linked worker can need
    many grants. Size the lookup for both the requests and the supplied names. -/
private def width (p : Checked) (trusted : List String) : Nat :=
  match trusted with
  | [] | [_] => 0
  | _ =>
    let requests := p.procs.foldl (fun n q => match q.decl.nativeLeaf with
      | none => n | some (.linked w) => n + w.grants.length | _ => n + 1) p.records.length
    if requests ≤ 1 then requests else min requests trusted.length

end NativeOrigins

/-- The loop report checks only C provider symbols. -/
def checkForeignOrigins (p : Checked) (trusted : List String) : Result Unit :=
  Analysis.withMembers (NativeOrigins.width p trusted) trusted fun granted =>
    NativeOrigins.check p.procs (NativeOrigins.foreign? granted)

/-- Exports, packages and services admit the same authority. Check C symbols,
    then reachable storage, then the remaining native and linked workers. -/
def checkNativeOrigins (p : Checked) (trusted : List String) : Result Unit :=
  Analysis.withMembers (NativeOrigins.width p trusted) trusted fun granted => do
    NativeOrigins.check p.procs (NativeOrigins.foreign? granted)
    NativeOrigins.check (← p.storageProviders) (NativeOrigins.storage? granted)
    NativeOrigins.check p.procs (NativeOrigins.leaf? granted)

theorem checkForeignOrigins_iff (p : Checked) (trusted : List String) :
    checkForeignOrigins p trusted = .ok () ↔
    ∀ q ∈ p.procs, ∀ symbol, q.decl.foreignSymbol = some symbol → q.decl.origin ∈ trusted := by
  simp only [checkForeignOrigins, Analysis.withMembers, NativeOrigins.check_iff]
  apply forall₂_congr
  intro q _
  cases binding : q.decl.foreignSymbol <;> by_cases granted : q.decl.origin ∈ trusted <;>
    simp [NativeOrigins.foreign?, binding, granted]

theorem checkNativeOrigins_foreign (granted : checkNativeOrigins p trusted = .ok ()) :
    checkForeignOrigins p trusted = .ok () := by
  obtain ⟨_, foreign, _⟩ := Result.bind_ok granted
  exact foreign

end Vive.Core
