-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Intervals
import Vive.Compiler.Correspondence.Framed.Indexed.Approach
import Vive.Compiler.Correspondence.Framed.FieldLoans

/-! A field loan always selects the declared field. A cell loan
    can also refuse, in which case control leaves this path. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Residents
open Core
open Frame.Order (Increasing Throughout)

inductive Loan where
  | cell (index : Arg)
  | member (path : Core.PlacePath)

def Loan.op (dst src : Nat) : Loan → Op
  | .cell i => .borrowCell dst src i
  | .member path => .borrow dst src path

def Loan.edge (lo hi n : Nat) : Loan → Bool
  | .cell _ => decide (n ≤ lo ∨ hi < n)
  | .member _ => true

structure Held (p : Frame.Order.Program) (q : CheckedProc) (lo hi dst src : Nat) (loan : Loan) : Prop where
  site : ∃ y n, p.read lo = some (.step (loan.op dst src) y n) ∧ loan.edge lo hi n
  order : Increasing p lo hi
  forward : lo < hi
  width : dst < q.decl.slots.length
  stable : Throughout p q lo hi (Frame.Homes.stable · dst)

def hold (p : Frame.Order.Program) (q : CheckedProc) (sites : Sites p q) (lo hi dst src : Nat) (loan : Loan) :
    Result (PLift (Held p q lo hi dst src loan)) :=
  match h : p.read lo with
  | some (.step op y n) => do
    if site : op = loan.op dst src ∧ loan.edge lo hi n then
      if timed : Increasing p lo hi ∧ lo < hi ∧ dst < q.decl.slots.length then
        let stable ← Frame.Order.throughout sites.pcs lo hi (Frame.Homes.stable · dst)
        return ⟨⟨y,n,by rwa [site.1] at h,site.2⟩,timed.1,timed.2.1,timed.2.2,stable.down⟩
      else throw s!"invalid loan interval from {lo} to {hi}"
    else throw s!"different acquisition at {lo}"
  | _ => .error s!"missing loan at {lo}"

def element : Ty → Option Ty
  | .array _ t | .buf t | .slots t | .slice t => some t
  | _ => none

abbrev Layout (p : Frame.Order.Program) (q : CheckedProc) (row : Ty) (names : List String) (path : Core.PlacePath) (leaf : Ty) :=
  FieldProjection.resolve p.graph.records q.decl.origin (.ref row) names = .ok (path,leaf)

end Vive.Compiler.Correspondence.Framed.Indexed.Residents
