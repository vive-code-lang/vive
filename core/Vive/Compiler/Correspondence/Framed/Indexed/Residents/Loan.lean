-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Operations.Retention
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

abbrev Held (p : Frame.Order.Program) (q : CheckedProc) (lo hi dst src : Nat) (loan : Loan) :=
  Operations.Held p q lo hi dst (loan.op dst src) (fun n => loan.edge lo hi n)

def hold (p : Frame.Order.Program) (q : CheckedProc) (sites : Sites p q) (lo hi dst src : Nat) (loan : Loan) :
    Result (PLift (Held p q lo hi dst src loan)) :=
  Operations.hold p q sites lo hi dst (loan.op dst src) (fun n => loan.edge lo hi n)

def element : Ty → Option Ty
  | .array _ t | .buf t | .slots t | .cell t | .slice t => some t
  | _ => none

abbrev Layout (p : Frame.Order.Program) (q : CheckedProc) (row : Ty) (names : List String) (path : Core.PlacePath) (leaf : Ty) :=
  FieldProjection.resolve p.graph.records q.decl.layoutSite (.ref row) names = .ok (path,leaf)

end Vive.Compiler.Correspondence.Framed.Indexed.Residents
