-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Surface.Frame

/-- One marker stands for the declared fields between two explicit ends. -/
inductive ArgumentRange (α β : Type) where
  | direct
  | invalid
  | gap (before : List α) (marker : α) (omitted : List β) (after_ : List α)

def alignArguments (args : List α) (fields : List β) (isRange : α → Bool) : ArgumentRange α β :=
  let (before,rest) := args.span (!isRange ·)
  match rest with
  | [] => .direct
  | marker :: after_ =>
    let given := before.length + after_.length
    if !after_.any isRange && given ≤ fields.length then
      .gap before marker ((fields.drop before.length).take (fields.length - given)) after_
    else .invalid

end Vive.Surface.Frame
