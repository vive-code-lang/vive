-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Projection

namespace Vive.Core.Reference.Library.Adapter.Raw

/-- A wrapper can borrow a retained argument for the call. Project the
    worker's reference back to the underlying value on both exits. -/
def loans? (args : List Vive.Core.Slot) (n : Nat) (shared : List Nat) : Option Layout :=
  let own := shared.filter (fun i => match args[i]? with
    | some s => !(s.ty matches .ref _)
    | none => false)
  if own.isEmpty then none else
    let fields (f : Nat → Layout.Place) :=
      (List.range n).map (fun i => if own.contains i then (f i).referent else f i)
    let out := fields .output
    some ⟨fields .input,.original,out,out⟩

@[nospecialize] def observe [DecidableEq W] [DecidableEq V] (layout : Option Layout) (text : Meaning)
    (spec : I → Call) (cfg : (p : Checked) → Family spec K W V p) : Contract :=
  match layout with
  | none => ⟨text,I,spec,fun p q => (cfg p).certify? q⟩
  | some l => fromFamily text l spec cfg

end Vive.Core.Reference.Library.Adapter.Raw
