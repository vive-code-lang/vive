import Vive.Values.IR

namespace Vive.Values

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

end Vive.Values
