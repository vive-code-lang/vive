-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Archive
import Vive.Surface.Package.Core
import Vive.Surface.Package.Files
import Vive.Source.Module.Frame

/-! The pure declaration updates used by manifest admission. A mixed
    file retains its parsed values, frame and physical call names. -/
namespace Vive.Surface.Package.Manifest

def dependencies (external : List Lean.Json) : Result Scope :=
  external.foldlM (fun s j => do return s.add (← Interface.fromApi j) false) {}

def signature (m : Interface) (filename text : String) : Result Interface := do
  let unit ← parseModule filename text .interface
  {m with path := filename}.collect unit filename false

structure Incoming where
  catalog : Interface
  unit : InputFile
  calls : Option Frame.Callables := none

def core (m : Interface) (filename text : String) (calls : Frame.Callables) : Incoming :=
  let (updated,defs) := coreNames m filename calls
  ⟨updated,⟨filename,m.name,text,none,none,defs⟩,some calls⟩

def nominals (m : Interface) (frame : Frame.Pending) : Frame.TypeBindings :=
  frame.unit.declarations.foldl (fun names d =>
    match Frame.TypeNames.declared? d with
    | some n => names.insert n (if frame.ordinary then memberName m.package m.name n else n)
    | none => names) m.nominals

def mixed (m : Interface) (filename text : String) (values : ParsedModule) (frame : Frame.Pending) : Result Incoming := do
  let parsed := if values.declarations.isEmpty then none else some values
  let owner ← parsed.elim (pure m) fun u => m.collect u filename true text
  unless values.name.text == m.name do throw s!"{filename}: expected module {m.name}, found {values.name.text}"
  let env ← Source.FrameInterface.ofModule frame.unit true
  let updated := (coreNames owner filename env.calls).1
  return ⟨{updated with nominals := nominals updated frame},⟨filename,m.name,text,parsed,frame,[]⟩,some env.calls⟩

def surface (m : Interface) (filename path text : String) : Result Incoming := do
  let (unit,frame?) ← readModuleFile filename text path .implementation
  if let some frame := frame? then
    return ← mixed m filename text unit (Frame.visibleProducts frame unit)
  if let some frame := Frame.productFrame? path unit then
    return ← mixed m filename text unit frame
  let updated ← m.collect unit filename true text
  return ⟨updated,⟨filename,m.name,text,unit,none,[]⟩,none⟩

def finalizerNames (m : Interface) := Std.HashSet.ofList (m.types.toList.filterMap fun (_,d) =>
  match d.value with
  | .resource (some f) => if d.isPublic then some f.text else none
  | _ => none)

def addFinalizer (names : Std.HashSet String) (file : String) (m : Interface) (d : Decl) : Result Interface := do
  unless names.contains d.name.text && !m.members.contains d.name.text do return m
  let .function f := d.value | return m
  let some result := f.result | failAt file d.name.toSite "S_SIGNATURE" "resource finalizer needs a result contract"
  let m ← m.insertMember ⟨d.name,false,f.params,result,f.effects.getD #[],f.exits⟩
  return {m with privateFinalizers := m.privateFinalizers.push d.name.text}

def finalizers (names : Std.HashSet String) (m : Interface) (file : InputFile) : Result Interface := do
  if file.module != m.name then return m
  let some src := file.parsed | return m
  src.declarations.foldlM (addFinalizer names file.disk) m

def complete (m : Interface) (units : Array InputFile) : Result Interface := do
  let names := finalizerNames m
  let m ← if names.isEmpty then pure m else units.foldlM (finalizers names) m
  for (name,scheme) in m.schemes do
    if m.members.contains name || m.types.contains name || m.core.contains name || m.forwards.contains name then
      throw s!"{m.name}: duplicate shared scheme declaration {name}"
    m.bindScheme scheme.unit.declarations[0]!
  return m

end Vive.Surface.Package.Manifest
