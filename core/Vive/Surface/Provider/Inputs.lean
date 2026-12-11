-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Plans

namespace Vive.Surface.Provider

/-- Physical indices are stable even when the prototype renames or
    reorders inputs. A loan needs an exact carrier and a fresh result. -/
def liveSlots (fs : Array Formal) (ty : Core.Ty) :=
  fs.zipIdx.filter fun (f,_) => f.entry && f.ty == ty

def vacantSlots (fs : Array Formal) :=
  fs.zipIdx.filter fun (f,_) => !f.entry

/-- Match against the entire argument list, including later arguments.
    Report the missing names in declaration order. -/
private def unmatched (formals : Array Formal) (args : Array (String × Core.Ty)) : String :=
  let supplied := Std.HashSet.ofList (args.toList.map (·.1))
  let missing := formals.toList.filterMap fun f =>
    if f.entry && !supplied.contains f.name then some s!"'{f.name}'" else none
  if missing.isEmpty then "" else ". Core still needs " ++ ", ".intercalate missing

private def unexpected (target : String) (formals : Array Formal) (args : Array (String × Core.Ty))
    (name : String) (ty : Core.Ty) : String := Id.run do
  if ty.isByteView then
    if let [f] := formals.toList.filter (fun f => f.entry && f.ty == ty) then
      return s!"{target}: Source view parameter '{name}' must match Core byte formal '{f.name}'"
  return s!"{target}: unexpected or duplicate parameter '{name}'{unmatched formals args}"

/-- Resolve named inputs before checking that every live slot is supplied exactly once. -/
structure Inputs where
  formals : Array Formal
  live : Std.HashMap String (Formal × Nat)

def Inputs.of (formals : Array Formal) : Inputs :=
  let live := formals.zipIdx.foldl (fun slots (f,i) =>
    if f.entry then slots.insert f.name (f,i) else slots) ({} : Std.HashMap String (Formal × Nat))
  ⟨formals,live⟩

def Inputs.wordReference? (inputs : Inputs) (name : String) : Option (Formal × Nat) :=
  inputs.live[name]?.filter (·.1.ty == .ref .word)

/-- A unique owner carrier can use a different Source name. Otherwise the
    formal name must disambiguate inputs of the same type. -/
def Inputs.owner (inputs : Inputs) (callee : String) (name : String)
    (ty : Core.Ty) : Except String (Formal × Nat) := do
  if let some f := inputs.live[name]?.filter (·.1.ty == ty) then return f
  match liveSlots inputs.formals ty with
  | #[] => throw s!"{callee}: no incoming {ty.spelling} for '{name}'"
  | #[one] => return one
  | several =>
    let names := String.intercalate ", " (several.toList.map fun (f,_) => s!"'{f.name}'")
    throw s!"{callee}: '{name}' is ambiguous. Match the Core input names {names} for {ty.spelling}."

def Inputs.bind (inputs : Inputs) (target : String) (args : Array (String × Core.Ty)) :
    Except String (Array Nat) := do
  let ⟨formals,live⟩ := inputs
  let mut live := live
  let mut mapping := #[]
  for (name,ty) in args do
    let some (formal,i) := live[name]? | throw (unexpected target formals args name ty)
    unless ty == formal.ty do throw s!"{target}: '{name}' requires {formal.ty.spelling}, got {ty.spelling}"
    mapping := mapping.push i
    live := live.erase name
  unless live.isEmpty do throw s!"{target}: missing a live Core formal{unmatched formals args}"
  return mapping

end Vive.Surface.Provider
