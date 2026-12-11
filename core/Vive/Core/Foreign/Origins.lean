-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Foreign.Grants

/-! Check host grants on the selected graph before native emission. -/
namespace Vive.Core

def checkNativeOrigins (p : Checked) (trusted : List String) : Result Unit := do
  for (r, a) in ← p.storageProviders do
    unless a.callee?.isSome || trusted.contains r.origin do
      throw s!"{a.description} for '{r.name}' requires --trust-foreign-module for '{r.origin}'"
  for q in p.procs do
    let require := fun (reason : String → String) => do
      if let some missing := q.providerGrants.find? (!trusted.contains ·) then throw (reason missing)
    match q.decl.nativeLeaf with
    | some (.linked _) => require fun missing =>
      s!"linked procedure '{q.decl.name}' requires host grant '{missing}'"
    | some (.assembly _) => require fun _ =>
      s!"assembly leaf '{q.decl.name}' requires --trust-asm-module for '{q.decl.origin}'"
    | some (.region ..) => require fun _ =>
      s!"native region '{q.decl.sourceName}' requires --trust-region-module for '{q.decl.origin}'"
    | some (.ambient _) => require fun _ =>
      s!"ambient floating instruction '{q.decl.name}' requires --trust-foreign-module for '{q.decl.origin}'"
    -- The C provider check reports the missing symbol and its declaring module.
    | some (.external _) | some (.indirect _) | none => pure ()

private def untrustedBinding (trusted : List String) (leaf : CheckedProc) : Option (String × String) :=
  leaf.decl.foreignSymbol.bind fun symbol =>
    if trusted.contains leaf.decl.origin then none else some (leaf.decl.origin, symbol)

/-- Only the host can grant native authority to a declaring module. Source
    imports and calls do not grant that authority to their dependencies. -/
def checkForeignOrigins (p : Checked) (trusted : List String) : Result Unit :=
  match p.procs.findSome? (untrustedBinding trusted) with
  | none => .ok ()
  | some (origin, symbol) => .error s!"foreign symbol '{symbol}' requires host trust for declaring module '{origin}'"

private theorem untrustedBinding_none (trusted : List String) (leaf : CheckedProc) :
    untrustedBinding trusted leaf = none ↔
    ∀ symbol, leaf.decl.foreignSymbol = some symbol → leaf.decl.origin ∈ trusted := by
  cases binding : leaf.decl.foreignSymbol <;> by_cases granted : leaf.decl.origin ∈ trusted <;>
    simp [untrustedBinding, binding, granted]

theorem checkForeignOrigins_iff (p : Checked) (trusted : List String) :
    checkForeignOrigins p trusted = .ok () ↔
    ∀ leaf ∈ p.procs, ∀ symbol, leaf.decl.foreignSymbol = some symbol → leaf.decl.origin ∈ trusted := by
  have all : checkForeignOrigins p trusted = .ok () ↔
      p.procs.findSome? (untrustedBinding trusted) = none := by
    cases h : p.procs.findSome? (untrustedBinding trusted) with
    | none => simp [checkForeignOrigins, h]
    | some pair => cases pair; simp [checkForeignOrigins, h]
  rw [all, List.findSome?_eq_none_iff]
  simp only [untrustedBinding_none]

end Vive.Core
