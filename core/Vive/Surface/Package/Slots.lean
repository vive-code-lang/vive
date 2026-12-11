-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
  {labels := Std.HashMap.ofList <| params.toList.map fun p => (p.1,SlotUse.reserved)}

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

def addLane (group : Group) (hint : String) (carrier : String) (live byValue : Bool) (index : Nat) : Group :=
  let mode := if byValue && carrier == "word" then Source.SlotMode.value else .place
  let (slots,name) := group.1.add ⟨lane hint index,some carrier,live,mode,none⟩ (live && index == 0)
  (slots,group.2.push name)

def Slots.group (s : Slots) (hint carrier : String) (width : Nat) (live byValue : Bool) : Group :=
  (Array.range width).foldl (fun g i => addLane g hint carrier live byValue i) (s,#[])

def resultLane (g : Group) (arg : String × Nat) : Group :=
  let (slot,name) := g.1.add ⟨s!"result{arg.2}",some arg.1,false,.place,none⟩
  (slot,g.2.push name)

def Slots.result (s : Slots) (carriers : Array String) : Group :=
  carriers.toList.zipIdx.foldl resultLane (s,#[])

end Allocation
end Vive.Surface.Package
