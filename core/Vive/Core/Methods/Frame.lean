-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ExitMasks
import Vive.Core.Check.LenderNames

/-! Positional procedure frames shared by static bindings, dispatch and callbacks. -/
namespace Vive.Core.Methods

structure Formal where
  ty : Ty
  entry : Bool
  yes : Bool
  no : Bool
  value : Bool
  origins : Option (LoanOrigin Nat)
  brand : Option Vive.Core.IR.FieldIdentity
  deriving BEq, DecidableEq

@[specialize] private def positionalOrigin (index : String → Nat) (origins : LoanOrigin String) : LoanOrigin Nat :=
  match origins.map index with
  | o@(.alternatives ..) =>
    match o.roots.mergeSort with
    | first :: rest => LoanOrigin.choices first rest ()
    | [] => o
  | o => o

/-- Prepare the slot projection once for a traversal or a comparison. -/
@[inline] private def withFormals (width : Nat) (d : Proc) (bindings : List (String × Ty))
    (read : (Slot → Formal) → α) : α :=
  d.withExitMasks width fun yes no =>
  Analysis.withMembers width d.valueInputs fun value =>
  Check.withSlotPositions d.args width fun index =>
    read fun s => ⟨s.ty.subst bindings, s.live, yes s.name, no s.name, value s.name,
      s.origins.map (positionalOrigin index), s.brand⟩

/-- Names belong to each declaration. Returned loans and both exit masks are
    compared in terms of the original formal positions. -/
def formals (d : Proc) (bindings : List (String × Ty)) : List Formal :=
  withFormals d.args.length d bindings fun slot => d.args.map slot

/-- Alternate call targets agree on slot types, copies, loan origins, brands
    and the grant states visible on each ordinary outcome. -/
def sameFrame (a : Proc) (bindings : List (String × Ty)) (b : Proc) :=
  let width := a.args.length
  let same := withFormals width a bindings fun left =>
    withFormals width b [] fun right => a.args.isEqv b.args fun x y => left x == right y
  same && a.capabilities.entry == b.capabilities.entry &&
  a.capabilities.yes == b.capabilities.yes && a.capabilities.no == b.capabilities.no

end Vive.Core.Methods
