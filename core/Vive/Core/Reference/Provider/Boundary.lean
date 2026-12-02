-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Callback

namespace Vive.Core.Reference.Provider
open FrameOccupancy

inductive Handler (source : Program) (p : Checked) (d : Proc) where
  | plain (absent : d.callback = none)
  | callback (q : CheckedProc) (target : Callback p d q)
      (body : Composition.Certificate source p q.decl.name true)

/-- The C declaration and, if present, its concrete callback. This is
    evidence about the checked graph, independent of any C implementation. -/
structure Boundary (source : Program) (p : Checked) (d : Proc) where
  symbol : String
  foreign : d.foreignSymbol = some symbol
  declaration : Foreign.checkDeclaration d symbol p.records = .ok ()
  abi : direct d = true
  handler : Handler source p d

theorem Boundary.shape (b : Boundary source p d) : Foreign.checkShape d p.records = .ok () := by
  obtain ⟨⟨⟩,checked,_⟩ := Result.bind_ok b.declaration
  exact checked

private def handlerFor (source : Program) (p : Checked) (d : Proc) : Result (Handler source p d) :=
  match cb : d.callback with
  | none => .ok (.plain cb)
  | some (name,[]) =>
    match hit : p.findProc? name with
    | none => .error ("missing callback " ++ name)
    | some q =>
      match checked : Foreign.checkCallback d q.decl [] p.records with
      | .error why => .error why
      | .ok () =>
        if plain : q.decl.args[0]!.origins.isNone then
          match Composition.certifySupplied source p q.decl.name with
          | .error e => .error ("callback " ++ e.procedure ++ ": " ++ e.reason)
          | .ok body =>
            have named : q.decl.name = name := by
              rw [Checked.findProc?_eq] at hit
              have same := List.find?_some hit
              exact beq_iff_eq.mp same
            .ok (.callback q ⟨by simpa [named] using cb,by simpa [named] using hit,checked,
              Option.isNone_iff_eq_none.mp plain⟩ body)
        else .error "the callback receiver must have no independent origin"
  | some _ => .error "callback requires a concrete specialization"

def certify (source : Program) (p : Checked) (q : CheckedProc) : Result (Boundary source p q.decl) :=
  match native : q.decl.foreignSymbol with
  | none => .error "expected a C provider"
  | some symbol =>
    match checked : Foreign.checkDeclaration q.decl symbol p.records with
    | .error why => .error why
    | .ok () =>
      if abi : direct q.decl then do
        let handler ← handlerFor source p q.decl
        return ⟨symbol,native,checked,abi,handler⟩
      else .error "the provider must retain scoped inputs and have no local storage"

end Vive.Core.Reference.Provider
