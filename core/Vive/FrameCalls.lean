import Vive.Language.Program

namespace Vive.FrameCalls

/-- Nominal identity stays with a storage position while its value changes. -/
structure Slot where
  name : String
  brand : Option (String × Nat) := none
  deriving DecidableEq

structure Proc where
  name : String
  origin : String
  isPrivate : Bool := false
  slots : List Slot

private def owned (owners : List (String × String)) (file : String) :
    Option (String × Nat) → Bool
  | none => true
  | some (brand, _) => owners.lookup brand == some file

/-- Only procedures in the defining file can use a private representation to
    implement a function with another calling convention. -/
private def checkSlots (owners : List (String × String)) (caller callee : Proc)
    (supplied : List Slot) : Except String Unit := do
  -- Core checks lengths, so missing slots only matter here if they have a brand.
  let length := max supplied.length callee.slots.length
  let brands (slots : List Slot) :=
    slots.map (·.brand) ++ List.replicate (length - slots.length) none
  for ((a, b), i) in ((brands supplied).zip (brands callee.slots)).zipIdx do
    if a != b && !(caller.origin == callee.origin &&
        owned owners caller.origin a && owned owners caller.origin b) then
      throw s!"frame mismatch calling '{callee.name}' at slot {i + 1}"

/-- Check the resolved instruction, including every arm emitted for dispatch.
    All frontends use the same physical cut that the ownership checker sees. -/
def check (owners : List (String × String)) (procs : Array Proc) (caller : Proc)
    (slotCount : Cut → Nat) (ins : Language.Instr Op Cut) : Except String Unit := do
  let pass := fun (id : Nat) (slots : List Slot) => do
    let some target := procs[id]? | throw "unknown procedure"
    if target.isPrivate && caller.origin != target.origin then
      throw s!"private procedure '{target.name}' is defined in {target.origin}"
    checkSlots owners caller target slots
  match ins with
  | .tail callee => pass callee caller.slots
  | .call cut callee _ _ => pass callee (caller.slots.take (slotCount cut))
  | .fork cut left right _ _ =>
    let n := slotCount cut
    pass left (caller.slots.take n)
    pass right (caller.slots.drop n)
  | _ => pure ()

end Vive.FrameCalls
