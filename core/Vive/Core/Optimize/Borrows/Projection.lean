-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation

namespace Vive.Core.Borrows

/-- The original object, or a path into it. Equal contents in another home
    never make it a substitute for this address. -/
structure Location where
  base : Nat
  path : PlacePath := {}
  deriving BEq, Inhabited, Repr

def Location.extend (loc : Location) (fieldsRev : List Nat) : Location :=
  {loc with path := loc.path.extend fieldsRev}

/-- Observations that can read through a shared loan of the entire storage object. -/
def observeStorage (resolve : Nat → Option Nat) : Op → Option Op
  | .len d r => return .len d (← resolve r)
  | .load d r i => return .load d (← resolve r) i
  | .capacity d r => return .capacity d (← resolve r)
  | .slen d r => return .slen d (← resolve r)
  | .scap d r => return .scap d (← resolve r)
  | .sfind d r i n => return .sfind d (← resolve r) i n
  | .smask d r i => return .smask d (← resolve r) i
  | .shas r i => return .shas (← resolve r) i
  | .borrowCell d r i => return .borrowCell d (← resolve r) i
  | .openSpan d r i n => return .openSpan d (← resolve r) i n
  | .openSlice d r i n => return .openSlice d (← resolve r) i n
  | _ => none

end Vive.Core.Borrows
