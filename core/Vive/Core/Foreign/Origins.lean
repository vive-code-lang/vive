-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.StorageProvider

/-! Check host grants on the selected graph before native emission. -/
namespace Vive.Core

def checkNativeOrigins (p : Checked) (trusted : List String) : Result Unit := do
  if let some selected := StorageProvider.required? p.records then
    let roots := p.procs.flatMap fun q => q.decl.slots.map (·.ty)
    for (r, a) in ← selected roots do
      unless a.callee?.isSome || trusted.contains r.origin do
        throw s!"{a.description} for '{r.name}' requires --trust-foreign-module for '{r.origin}'"
  for leaf in p.procs do
    if let some (.linked w) := leaf.decl.nativeLeaf then
      if let some missing := w.grants.find? (!trusted.contains ·) then
        throw s!"linked procedure '{leaf.decl.name}' requires host grant '{missing}'"
    if leaf.decl.nativeLeaf matches some (.assembly _) then
      unless trusted.contains ("asm:" ++ leaf.decl.origin) do
        throw s!"assembly leaf '{leaf.decl.name}' requires --trust-asm-module for '{leaf.decl.origin}'"
    if leaf.decl.isRegion then
      unless trusted.contains ("region:" ++ leaf.decl.origin) do
        throw s!"native region '{leaf.decl.sourceName}' requires --trust-region-module for '{leaf.decl.origin}'"
    if leaf.decl.nativeLeaf matches some (.ambient _) then
      unless trusted.contains leaf.decl.origin do
        throw s!"ambient floating instruction '{leaf.decl.name}' requires --trust-foreign-module for '{leaf.decl.origin}'"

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
