-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Reader
import Vive.Core.Reference.Provider.Callback

namespace Vive.Core.Reference.Provider
open FrameOccupancy

inductive Handler (source : Program) (p : Checked) (d : Proc) where
  | plain (absent : d.callback = none)
  | callback (q : CheckedProc) (target : Callback p d q)
      (body : Composition.Certificate source p q.decl.name true)

/-- An external symbol and a native instruction are different sources of
    results. Both cross the logical boundary with a declared frame. -/
inductive Binding (records : List Record) (d : Proc) : Prop where
  | external (symbol : d.foreignSymbol = some s) (ok : Foreign.checkDeclaration d s records = .ok ())
      (buffers : Foreign.checkTransfers d = .ok ())
  | instruction (ok : Foreign.checkInstruction d records = .ok ())
      (shape : Foreign.checkShape d records = .ok ())

structure Boundary (source : Program) (p : Checked) (d : Proc) where
  binding : Binding p.records d
  abi : direct d = true
  handler : Handler source p d

theorem Boundary.shape (b : Boundary source p d) : Foreign.checkShape d p.records = .ok () := by
  cases b.binding with
  | external _ checked buffers =>
    obtain ⟨⟨⟩,valid,_⟩ := Result.bind_ok checked
    simp [Foreign.checkShape,valid,buffers,bind,Except.bind]
  | instruction _ checked => exact checked

private def bindingFor (d : Proc) (records : List Record) : Result (PLift (Binding records d)) :=
  match native : d.foreignSymbol with
  | some symbol =>
    match checked : Foreign.checkDeclaration d symbol records with
    | .error why => .error why
    | .ok () =>
      -- The provider model accounts for transferred buffer descriptors.
      -- A host growing a live buffer through a loan needs native execution.
      match buffers : Foreign.checkTransfers d with
      | .error _ => .error "buffer reentry requires a native host"
      | .ok () => .ok ⟨.external native checked buffers⟩
  | none =>
    match checked : Foreign.checkInstruction d records with
    | .error why => .error why
    | .ok () =>
      match shape : Foreign.checkShape d records with
      | .error why => .error why
      | .ok () => .ok ⟨.instruction checked shape⟩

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
  if abi : direct q.decl then do
    let binding ← bindingFor q.decl p.records
    let handler ← handlerFor source p q.decl
    return ⟨binding.down,abi,handler⟩
  else .error "the provider must retain scoped inputs and have no local storage"

end Vive.Core.Reference.Provider
