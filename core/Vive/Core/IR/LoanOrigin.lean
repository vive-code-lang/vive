-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core

/-- A read can derive from any one of several parents. A product retains every
    component, in the order of the roles declared by the record. Only an exact
    origin can carry a projection from its parent. -/
inductive LoanOrigin (α : Type) (projection : Type := Unit) where
  | exact (root : α) (path : projection)
  | alternatives (first second : α) (others : List α)
  | product (left right : α)
  deriving DecidableEq, Repr, Inhabited, BEq

def LoanOrigin.choices (first : α) (others : List α) (path : p) : LoanOrigin α p :=
  match others with
  | [] => .exact first path
  | second :: rest => .alternatives first second rest

def LoanOrigin.first : LoanOrigin α p → α
  | .exact a _ | .alternatives a .. | .product a _ => a

def LoanOrigin.roots : LoanOrigin α p → List α
  | .exact a _ => [a] | .alternatives a b rest => a :: b :: rest | .product a b => [a,b]

@[simp] def LoanOrigin.contains [BEq α] (origin : α) : LoanOrigin α p → Bool
  | .exact a _ => origin == a
  | .alternatives a b rest => origin == a || origin == b || rest.contains origin
  | .product a b => origin == a || origin == b

def LoanOrigin.mapM [Monad m] (root : α → m β) (path : p → q) : LoanOrigin α p → m (LoanOrigin β q)
  | .exact a f => return .exact (← root a) (path f)
  | .alternatives a b rest => return .alternatives (← root a) (← root b) (← rest.mapM root)
  | .product a b => return .product (← root a) (← root b)

def LoanOrigin.map (f : α → β) (origin : LoanOrigin α p) : LoanOrigin β p :=
  Id.run (origin.mapM (pure ∘ f) id)

def LoanOrigin.exact? : LoanOrigin α p → Option α
  | .exact root _ => some root | _ => none

def LoanOrigin.product? : LoanOrigin α p → Option (α × α)
  | .product left right => some (left,right) | _ => none

end Vive.Core
