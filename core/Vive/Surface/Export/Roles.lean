-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers.Render
import Vive.Source.Procedure
import Vive.Surface.Export.Provider
import Vive.Surface.Spelling
import Vive.SourceSlots.Names

namespace Vive.Surface.Export
open Source

/-- Reassemble qualified splices from their ordered role paths. Each
    child is declared before its parent, and the root is the entry list. -/
private def arguments (offset : Nat) (fields : List (List String × String)) : List String × String := Id.run do
  let groupName := fun i => "_Inputs" ++ toString (offset+i)
  let mut indices : Std.HashMap (Nat × String) Nat := {}
  let mut groups : Array (Array String) := #[#[]]
  for (path,field) in fields do
    let mut parent := 0
    for name in path do
      let key := (parent,name)
      if let some i := indices[key]? then parent := i
      else
        let i := groups.size
        indices := indices.insert key i
        groups := (groups.modify parent (·.push (".." ++ spellName name ++ ":" ++ groupName i))).push #[]
        parent := i
    groups := groups.modify parent (·.push field)
  let args := fun i => "(" ++ ", ".intercalate groups[i]!.toList ++ ")"
  let mut declarations := []
  for i in [1:groups.size] do
    declarations := ("signature " ++ groupName i ++ args i) :: declarations
  return (declarations,args 0)

private def spellProcedure (name : String) :=
  if !name.contains ':' || !name.contains '-' then spellTarget name else
    match Core.typeApplication name with
    | .ok (base,params) => spellPlace base ++ "<" ++ ",".intercalate (spellFields params false) ++ ">"
    | .error _ => spellTarget name

/-- Physical masks omit consumption and the order of returned inputs.
    Reconstruct a role header whose projection has the same slot order. -/
def roleHeader? (d : Declaration) (result? : Option String) (offset : Nat) : Option (List String × String) := do
  guard (["proc","extern"].contains d.words.head!)
  let proc ← d.publicLabels.procedure
  let sig := proc.frame
  let roles ← sig.logical
  let slots := sig.formals
  let byName := Std.HashMap.ofList (slots.map fun f => (f.name,f))
  let success := Std.HashSet.ofList roles.success
  let fresh := (roles.success ++ roles.failure.filter (!success.contains ·)).filter (!byName[·]!.live)
  let live := slots.filter (·.live)
  let ordinary := slots.map (·.name) == live.map (·.name) ++ fresh
  -- A lifted worker may append captures after an anonymous result or
  -- retain a captured take without returning it as a logical result.
  -- Such a worker needs the full physical header.
  if d.isPrivate then
    guard (ordinary || !success.contains SourceSlots.anonymousResult ||
      slots.getLast?.any (·.name == SourceSlots.anonymousResult))
    let visible (e : Exit) (names : List String) :=
      e.withLive fun kept => Analysis.withMembers roles.consumed.names.length names fun returned =>
        roles.consumed.names.all fun n => !kept byName[n]! || returned n
    unless roles.consumed.names.isEmpty do
      guard (visible sig.ok roles.success && visible sig.err roles.failure)
  let declared := if ordinary then live else slots.takeWhile (·.name != SourceSlots.anonymousResult)
  let known := Std.HashSet.ofList (declared.map (·.name))
  let paths := Std.HashMap.ofList (roles.inputPaths?.getD [])
  let defaults := Std.HashMap.ofList (roles.defaults?.getD [])
  let label := fun n => spellPlace ((paths[n]?).elim n (".".intercalate ·))
  let ty := fun (f : Formal) => spellType (Frame.mapAnchors (f.type.getD "vacant") label)
  let param := fun (f : Formal) =>
    let path := (paths[f.name]?).getD [f.name]
    let mode := if !f.live then "" else match f.mode with
      | .edit => "edit " | .value => "val " | .place => "take " | .read => ""
    let init := (defaults[f.name]?).elim "" (fun v => "=" ++ toString v)
    (path.dropLast,mode ++ spellName path.getLast! ++ (if f.live then ":" else "?:") ++ ty f ++ init)
  let (groups,ins) := arguments offset (declared.map param)
  let exit := fun (mark : String) (names : List String) (seen : String → Bool) =>
    let fields := names.map fun n => if seen n then label n else spellName n ++ ":" ++ ty byName[n]!
    if fields.isEmpty then "" else mark ++ ", ".intercalate fields
  let ok := if success.contains SourceSlots.anonymousResult then ":" ++ ty byName[SourceSlots.anonymousResult]!
    else exit " -> " roles.success known.contains
  let err := exit " ! " roles.failure fun n => known.contains n || success.contains n
  let spawn := sig.spawn?.elim "" fun allow => if allow then " !{spawn}" else " !{}"
  let pre := (if d.isPrivate then d.words else "pub" :: d.header.words).takeWhile (· != "proc")
  let kind := if ordinary then "fn" else "proc"
  let head := " ".intercalate (pre ++ [kind,spellProcedure proc.name])
  let hint := match d.words.drop 2 with
    | "cold" :: "deadlock_free" :: _ => " cold [deadlock_free]"
    | "cold" :: _ => " cold "
    | "deadlock_free" :: _ => " [deadlock_free]"
    | _ => ""
  let target ← if d.words.head? == some "extern" then foreignTarget? d
    else some ("core" ++ result?.elim "" (fun n => "(" ++ spellName (SourceSlots.operandLabel n) ++ ")"))
  return (groups,head ++ hint ++ ins ++ ok ++ err ++ spawn ++ " = " ++ target)

end Vive.Surface.Export
