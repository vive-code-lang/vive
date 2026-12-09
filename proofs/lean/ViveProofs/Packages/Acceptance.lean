-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Preparation
import ViveProofs.Packages.Acceptance.Exports

/-! VC-012/017. Complete successful-request criterion for the package
    planner. Placement selects the workers and their providers; the
    recipe stage checks the types, inline headers and exported names.
    C declaration ordering is checked later during native lowering. -/
namespace ViveProofs.Packages.Acceptance
open Vive.Core Vive.Compiler.Package
variable {req : LinkRequest} {units : List Vive.Compiler.Package.Unit}

theorem planned (ran : Receipts.before req units = .ok l) :
    (∃ out, req.compile units = .ok out) ↔ Ready l req.exports (req.options units) := by
  rw [Receipts.run,ran]
  exact accepts

def Accepted (req : LinkRequest) (units : List Vive.Compiler.Package.Unit) :=
  Preparation.Accepted req units ∧ ∀ l, Receipts.before req units = .ok l → Ready l req.exports (req.options units)

def Law := ∀ req units, (∃ out, req.compile units = .ok out) ↔ Accepted req units

theorem criterion (preflight : Preparation.Law) : Law := by
  intro request images
  constructor
  · rintro ⟨out,ok⟩
    refine ⟨?_,fun _ h => (planned h).mp ⟨out,ok⟩⟩
    rw [Receipts.run] at ok
    obtain ⟨l,ran,_⟩ := Result.bind_ok ok
    exact (preflight request images).mp ⟨l,ran⟩
  · rintro ⟨yes,after⟩
    obtain ⟨l,ok⟩ := (preflight request images).mpr yes
    exact (planned ok).mpr (after l ok)

/-- The driver resolves the implicit cleanup roots before ordinary placement.
    Every product has the same grant and plan checks as an explicit request. -/
theorem resolved_source {p : Checked} {expanded : LinkRequest}
    (linked : link units = .ok p) (names : req.explicitRoots p = .ok expanded) :
    req.compileSources units = expanded.compile units := by
  simp only [LinkRequest.compileSources,LinkRequest.compile,linked,bind,Except.bind,names]

theorem checked_source (accepted : Law) (built : req.compileSources units = .ok out) :
    ∃ p expanded, link units = .ok p ∧ req.explicitRoots p = .ok expanded ∧
      expanded.trusted = req.trusted ∧ Accepted expanded units := by
  obtain ⟨p,linked,rest⟩ := Result.bind_ok built
  obtain ⟨expanded,names,_⟩ := Result.bind_ok rest
  refine ⟨p,expanded,linked,names,?_,(accepted expanded units).mp ⟨out,?_⟩⟩
  · unfold LinkRequest.explicitRoots at names
    split at names
    · contradiction
    obtain ⟨_,_,done⟩ := Result.bind_ok names
    obtain ⟨_,_,done⟩ := Result.bind_ok done
    split at done <;> cases done <;> rfl
  · rwa [resolved_source linked names] at built

def certify : Result (PLift Law) := Preparation.certify.map fun h => ⟨criterion h.down⟩

end ViveProofs.Packages.Acceptance
