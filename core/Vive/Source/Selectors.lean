-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Source.LayoutQuery

namespace Vive.Source

/-- Field and tag names, layouts and boolean literals retain their
    written spelling when a local binding shadows that name. Positions include the opcode at index zero. -/
def selector (op : String) (index : Nat) : Bool :=
  match op with
  | "borrow.place" | "read.place" => index ≥ 3
  | "view.project" => index ≥ 4
  | "field" | "ref.field" | "slots.exchange_field" | "bytes.write" => index == 3
  | "bytes.read" | "slice.read" => index == 4
  | "inject" | "case" | "bool-set" => index == 2
  | _ => LayoutQuery.typeOperand op index

end Vive.Source
