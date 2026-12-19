-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall.Hex
import Vive.Core.Declarations.Names
import Vive.Source.Module.Files
import Lean.Data.Trie

/-! Keep declaration identity during resolution. At the review boundary,
    spell a selected name in its supplier's namespace. -/
namespace Vive.Surface.Driver

structure SelectionNames where
  modules : Thunk (Lean.Data.Trie (String.Pos × String)) := .pure {}
  origin : String → String := id

namespace SelectionNames

/-- The linker prefixes imported names by file. An explicitly marked
    nominal without an import prefix belongs to the root file. -/
def ofFiles (files : Source.Files) (origin : String → String) : SelectionNames :=
  let modules := Core.deferredIndex fun _ => Id.run do
    let (root,_) :: _ := files.texts | return {}
    let prefixes := files.modulePrefixes ((_root_.System.FilePath.mk root).parent.getD ".")
    let mut out : Lean.Data.Trie _ := {}
    for (file,_) in files.texts do
      let stem := if file == root then Core.TypeExpr.nominalPrefix else prefixes.get file
      out := out.insert stem (stem.endPos,origin file ++ "#")
    return out
  {modules,origin}

/-- A selective archive query can omit its supplier's unused declarations.
    A package link already carries the owner, module and exact source label. -/
private def linked? (names : SelectionNames) (key : String) : Option String := do
  if key.startsWith "#`module_" || key.startsWith Core.TypeExpr.nominalPrefix then
    let (pos,file) ← Lean.Data.Trie.matchPrefix key names.modules.get 0
    return file ++ key.extract pos key.endPos
  if let some p := key.dropPrefix? Core.TypeExpr.parameterPrefix <|> key.dropPrefix? "#`frame_" then return p.toString
  let part ← key.dropPrefix? "#`mixed_"
  let id := part.takeWhile fun c => c.isAlphanum || c == '_'
  let suffix := key.extract id.stopPos key.endPos
  let pieces ← (id.toString.split (· == '_')).mapM fun s => do
    String.fromUTF8? (← (Compiler.HostCall.decodeHex s).toOption)
  match pieces with
  | [pkg,mod,name] =>
    let owner := if mod.isEmpty then pkg else pkg ++ "/" ++ mod
    return owner ++ "::" ++ (if name.front == '@' then name.drop 1 else name) ++ suffix
  | [pkg,"",file,name] => return pkg ++ "/" ++ file ++ "#" ++ name ++ suffix
  | _ => none

/-- A frame slot or applied type can contain several marked names. -/
def spell (names : SelectionNames) (text : String) : String := Id.run do
  unless text.contains '#' do return text
  let display := fun k => (names.linked? k).getD k
  if text.front == '#' && !(text.drop 1).contains '#' then return display text
  let head :: parts := text.split (· == '#') | return text
  return parts.foldl (fun s part => s ++ display ("#" ++ part)) head

/-- A private checked worker retains the defining file. File queries use
    relative paths and installed module names, as issued outputs do. -/
def target (names : SelectionNames) (text : String) : String :=
  let head := Source.Targets.name text
  let key := (Source.Targets.bound? head).getD head
  let n := if let some (label,file) := Text.splitFirst? key '@' then
    names.origin file ++ "#" ++ names.spell label else names.spell key
  n ++ names.spell (text.extract head.endPos text.endPos)

def publicWorkers (modules : List Source.FileExports) :=
  Std.HashSet.ofList <| modules.flatMap fun m =>
    m.procedures.values ++ m.inherent.values.flatMap (·.values)

/-- Name only public operations and the types visible through their slots,
    declared aliases and readable fields. The declaration view excludes opaque storage. -/
def authorityNames (names : SelectionNames) (modules : List Source.FileExports)
    (workers : Thunk (List Core.Proc)) (sources : Source.Symbols)
    (closure : Std.HashSet String → List String → Source.Reachable.Paths) :
    (String → String) × (String → Option String) :=
  let authored := fun n => sources.getD n n
  let operations := Core.deferredIndex fun _ => publicWorkers modules
  let visible := Core.deferredIndex fun _ =>
    let slots := workers.get.flatMap fun w =>
      if operations.get.contains (authored w.name) then Core.Declarations.typeReferences (w.args.map (·.ty)) else []
    closure operations.get (modules.flatMap (·.nominals.values) ++ slots)
  let nominal := fun n => if visible.get.contains (Core.TypeExpr.nominalKey n) then names.spell n else ""
  let role := fun worker =>
    let n := authored worker
    if operations.get.contains n then some (names.target n) else none
  (nominal,role)

end SelectionNames
end Vive.Surface.Driver
