-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Projection

namespace Vive.Core.Reference.Library.Adapter.Raw

/-- Recover the declared one-field receiver from its worker loan. -/
def wrapper (proc : CheckedProc) (slot : Layout.Place) :=
  let owner := slot.referent.box
  if proc.decl.args.head?.any (fun s => s.ty matches .ref _) then owner.loan else owner

def reframe (n : Nat) (map : Nat → Layout.Place → Layout.Place) : Layout :=
  let slots (f : Nat → Layout.Place) := (List.range n).map fun i => map i (f i)
  let out := slots .output
  ⟨slots .input,.original,out,out⟩

/-- A wrapper can borrow a retained argument for the call. Project the
    worker's reference back to the underlying value on both exits. -/
def loans? (args : List Vive.Core.Slot) (n : Nat) (shared : List Nat) : Option Layout :=
  let own := shared.filter (fun i => match args[i]? with
    | some s => !(s.ty matches .ref _)
    | none => false)
  if own.isEmpty then none else
    some (reframe n fun i x => if own.contains i then x.referent else x)

@[nospecialize] def observe [DecidableEq W] [DecidableEq V] (layout : Option Layout) (text : Meaning)
    (spec : I → Call) (cfg : (p : Checked) → Family spec K W V p) : Contract :=
  match layout with
  | none => ⟨text,I,spec,fun p q => (cfg p).certify? q⟩
  | some l => fromFamily text l spec cfg

end Vive.Core.Reference.Library.Adapter.Raw
