-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Header

/-! Final header publication decorates a local procedure with its
    arithmetic and progress metadata or emits the named C binding.
    Both preserve the logical procedure and exit fields. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface.Frame.Logical (Header Provider Prepared decorate asForeign completeHeader)

inductive Finished (p : Prepared) (source : Header) : Header → Prop
  | local_ (none_ : p.provider = none)
      (closed : ¬(source.needsResultType && (!source.declaration.isPrivate || p.peer?.isSome))) :
      Finished p source (decorate p source)
  | external_ (yes : p.provider = some b) (hot : source.declaration.procedure.get!.cold = false)
      (noBody : source.expression = #[]) (plain : Vive.Surface.Frame.Logical.hasBodyMarker p.tokens = false) : Finished p source (asForeign b source)

theorem finished_iff : completeHeader path ts p h = .ok result ↔ Finished p h result := by
  unfold completeHeader
  constructor
  · cases has : p.provider with
    | none =>
      intro done
      simp only [bind,Except.bind,pure,Except.pure] at done
      split at done
      · contradiction
      · rename_i closed
        cases done
        exact .local_ has closed
    | some binding =>
      intro done
      simp only [bind,Except.bind,pure,Except.pure] at done
      split at done
      · contradiction
      · rename_i condition
        simp at condition
        cases done
        exact .external_ has condition.1.1 condition.1.2 condition.2
  · intro hit
    cases hit with
    | local_ no closed => simp [no,closed,pure,Except.pure,bind,Except.bind]
    | external_ b hot empty plain => simp [b,hot,empty,plain,pure,Except.pure,bind,Except.bind]

theorem Finished.keeps (h : Finished p source out) :
    out.declaration.procedure = source.declaration.procedure ∧ out.inputs = source.inputs ∧
      out.outputs = source.outputs ∧ out.failure = source.failure ∧ out.expression = source.expression := by
  cases h <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Finished.site (h : Finished p source out) :
    out.declaration.header.file = source.declaration.header.file ∧
      out.declaration.header.number = source.declaration.header.number ∧
      out.declaration.header.column = source.declaration.header.column := by
  cases h with
  | local_ =>
    unfold decorate
    dsimp only
    split <;> exact ⟨rfl,rfl,rfl⟩
  | external_ => exact ⟨rfl,rfl,rfl⟩

theorem Finished.mode (h : Finished p source out) (ordinary : p.provider = none) :
    out.declaration.wordArithmetic = p.mode ∧ out.declaration.arithmeticColumn = p.column := by
  cases h with
  | local_ => exact ⟨rfl,rfl⟩
  | external_ yes => simp [ordinary] at yes

end ViveProofs.Parser.Headers
