-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Intervals
import Vive.Compiler.Correspondence.Framed.Indexed.Inputs

/-! A physical slot keeps the result of the marked source
    operation through a specified lexical interval. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Operations
open Core
open Frame.Order (Increasing Throughout)

structure Held (p : Frame.Order.Program) (q : CheckedProc) (lo hi dst : Nat) (action : Op) (edge : Nat → Bool) : Prop where
  site : ∃ y n, p.read lo = some (.step action y n) ∧ edge n
  order : Increasing p lo hi
  forward : lo < hi
  width : dst < q.decl.slots.length
  stable : Throughout p q lo hi (Frame.Homes.stable · dst)

def hold (p : Frame.Order.Program) (q : CheckedProc) (sites : Sites p q) (lo hi dst : Nat) (action : Op) (edge : Nat → Bool) :
    Result (PLift (Held p q lo hi dst action edge)) :=
  match h : p.read lo with
  | some (.step op y n) => do
    if site : op = action ∧ edge n then
      if timed : Increasing p lo hi ∧ lo < hi ∧ dst < q.decl.slots.length then
        let stable ← Frame.Order.throughout sites.pcs lo hi (Frame.Homes.stable · dst)
        return ⟨⟨y,n,by rwa [site.1] at h,site.2⟩,timed.1,timed.2.1,timed.2.2,stable.down⟩
      else throw s!"invalid operand interval from {lo} to {hi}"
    else throw s!"different acquisition at {lo}"
  | _ => .error s!"missing acquisition at {lo}"

end Vive.Compiler.Correspondence.Framed.Indexed.Operations
