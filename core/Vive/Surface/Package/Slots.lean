-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Analysis.Tables
import Vive.Surface.Lowering.Layout
import Vive.Surface.NameSupply

/-! Allocate lexical and generated names in a single physical procedure.
    Reserve authored inputs before distributing secondary words. -/
namespace Vive.Surface.Package

namespace Allocation

inductive SlotUse where
  | reserved
  | assigned

abbrev Labels := Std.HashMap String SlotUse

structure Slots where
  labels : Labels
  formals : Array Source.Formal := #[]

def reserve (params : Array (String × Ty)) : Slots :=
  {labels := Analysis.toMapArray params fun p => (p.1,SlotUse.reserved)}

/-- Only a parameter's primary lane can take its reserved label. -/
def choose (labels : Labels) (preferred : String) (primary : Bool) :=
  match labels[preferred]? with
  | none => preferred
  | some .reserved => if primary then preferred else free
  | some .assigned => free
where
  free := (NameSupply.first labels.contains (preferred ++ "_") 1).2

def Slots.add (s : Slots) (formal : Source.Formal) (primary := false) : Slots × String :=
  let name := choose s.labels formal.name primary
  (⟨s.labels.insert name .assigned,s.formals.push {formal with name}⟩,name)

abbrev Group := Slots × Array String

def lane (hint : String) (index : Nat) := if index == 0 then hint else s!"{hint}_{index}"

/-- Unpack the group before extending either member. Retaining the group
    during `Slots.add` would copy the labels and formals at every lane. -/
@[inline] private def pushLane (group : Group) (formal : Source.Formal) (primary : Bool) : Group :=
  let (slots,names) := group
  let (slots,name) := slots.add formal primary
  (slots,names.push name)

def addLane (group : Group) (hint : String) (carrier : String) (live : Bool) (mode : Source.SlotMode) (index : Nat) : Group :=
  pushLane group ⟨lane hint index,some carrier,live,mode,none⟩ (live && index == 0)

def Slots.group (s : Slots) (hint carrier : String) (width : Nat) (live : Bool) (mode : Source.SlotMode) : Group :=
  Analysis.Indexed.foldlRange width (s,#[]) fun g i => addLane g hint carrier live mode i

@[inline] def resultLane (g : Group) (arg : String × Nat) : Group :=
  pushLane g ⟨s!"result{arg.2}",some arg.1,false,.place,none⟩ false

def Slots.result (s : Slots) (carriers : Array String) : Group :=
  Analysis.Indexed.foldlArray carriers (s,#[]) fun g i carrier => resultLane g (carrier,i)

end Allocation
end Vive.Surface.Package
