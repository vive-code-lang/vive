-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.Labels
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
        groups := (groups.modify parent (·.push (".." ++ name ++ ":" ++ groupName i))).push #[]
        parent := i
    groups := groups.modify parent (·.push field)
  let args := fun i => "(" ++ ", ".intercalate groups[i]!.toList ++ ")"
  let mut declarations := []
  for i in [1:groups.size] do
    declarations := ("signature " ++ groupName i ++ args i) :: declarations
  return (declarations,args 0)

/-- Physical masks omit consumption and the order of returned inputs.
    Reconstruct a role header whose projection has the same slot order. -/
def roleHeader? (d : Declaration) (result? : Option String) (offset : Nat) : Option (List String × String) := do
  guard (!d.isPrivate && d.words.head? == some "proc")
  let proc ← d.publicLabels.procedure
  let sig := proc.frame
  let roles ← sig.logical
  let slots := sig.formals
  let byName := Std.HashMap.ofList (slots.map fun f => (f.name,f))
  let success := Std.HashSet.ofList roles.success
  let fresh := (roles.success ++ roles.failure.filter (!success.contains ·)).filter (!byName[·]!.live)
  let live := slots.filter (·.live)
  let ordinary := slots.map (·.name) == live.map (·.name) ++ fresh
  let declared := if ordinary then live else slots.takeWhile (·.name != SourceSlots.anonymousResult)
  let known := Std.HashSet.ofList (declared.map (·.name))
  let paths := Std.HashMap.ofList (roles.inputPaths?.getD [])
  let defaults := Std.HashMap.ofList (roles.defaults?.getD [])
  let label := fun n => (paths[n]?).elim n (".".intercalate ·)
  let ty := fun (f : Formal) => Frame.mapAnchors (f.type.getD "vacant") label
  let param := fun (f : Formal) =>
    let path := (paths[f.name]?).getD [f.name]
    let mode := if !f.live then "?" else match f.mode with
      | .edit => "edit " | .value => "val " | .place => "take " | .read => ""
    let init := (defaults[f.name]?).elim "" (fun v => "=" ++ toString v)
    (path.dropLast,mode ++ path.getLast! ++ ":" ++ ty f ++ init)
  let (groups,ins) := arguments offset (declared.map param)
  let exit := fun (mark : String) (names : List String) (seen : String → Bool) =>
    let fields := names.map fun n => if seen n then label n else n ++ ":" ++ ty byName[n]!
    if fields.isEmpty then "" else mark ++ ", ".intercalate fields
  let ok := if success.contains SourceSlots.anonymousResult then ":" ++ ty byName[SourceSlots.anonymousResult]!
    else exit " -> " roles.success known.contains
  let err := exit " ! " roles.failure fun n => known.contains n || success.contains n
  let spawn := sig.spawn?.elim "" fun allow => if allow then " !{spawn}" else " !{}"
  let policy := if d.header.words.head? == some "policy" then "policy " else ""
  let kind := if ordinary then "fn " else "proc "
  let flags := (d.words.drop 2).takeWhile (["cold","deadlock_free"].contains ·)
  let hint := if flags.isEmpty then "" else " " ++ " ".intercalate flags ++ " "
  let core := " = core" ++ result?.elim "" (fun n => "(" ++ n ++ ")")
  return (groups,"pub " ++ policy ++ kind ++ proc.name ++ hint ++ ins ++ ok ++ err ++ spawn ++ core)

end Vive.Surface.Export
