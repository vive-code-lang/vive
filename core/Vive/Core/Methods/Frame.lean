-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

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

/-- Names belong to each declaration. Returned loans and both exit masks are
    compared in terms of the original formal positions. -/
def formals (d : Proc) (bindings : List (String × Ty)) : List Formal :=
  let index := (d.args.map (·.name)).idxOf
  let canonical := fun (origins : LoanOrigin String) => match origins.map index with
    | o@(.alternatives ..) =>
      match o.roots.mergeSort with
      | first :: rest => LoanOrigin.choices first rest ()
      | [] => o
    | o => o
  d.args.map fun s => ⟨s.ty.subst bindings, s.live, d.liveOnExit true s, d.liveOnExit false s,
    d.valueInputs.contains s.name, s.origins.map canonical, s.brand⟩

/-- Alternate call targets agree on slot types, copies, loan origins, brands
    and the grant states visible on each ordinary outcome. -/
def sameFrame (a : Proc) (bindings : List (String × Ty)) (b : Proc) :=
  formals a bindings == formals b [] && a.capabilities.entry == b.capabilities.entry &&
  a.capabilities.yes == b.capabilities.yes && a.capabilities.no == b.capabilities.no

end Vive.Core.Methods
