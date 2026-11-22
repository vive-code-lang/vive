-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs
import Vive.Core.Instantiation
import Vive.Core.Parallel.Site
import Vive.Core.StorageAllocator
import Vive.Identifier

namespace Vive.Compiler.Package
open Core
private partial def nominalIdentities (records : List Record) : Ty → List String
  | .named n ts =>
    let record := records.find? (·.name == n)
    let provider := (record.bind (·.hostBinding)).toList.flatMap fun h =>
      [h.typeIdentity,h.dropSymbol,toString h.size,toString h.alignment]
    let pool := (record.bind (·.allocator)).toList.flatMap fun a => [a.allocate, a.release]
    (record.map (·.origin)).toList ++ provider ++ pool ++ ts.flatMap (nominalIdentities records)
  | .array _ t | .view _ t | .buf t | .slots t | .slice t | .compact t | .ref t => nominalIdentities records t
  | _ => []

def workerSymbol (records : List Record) (p : CheckedProc) (i : ProcInstance) (providers : List String := []) :=
  let types := i.types.flatMap fun t => t.spelling :: nominalIdentities records t
  "vive_pkg_" ++ String.join ((p.decl.linkageOrigin.getD p.decl.origin :: i.name :: (types ++ providers)).map Vive.Identifier.component)

/-- Bindings selected by an instance participate in its linkage identity,
    including selections forwarded by another generic. The common case
    without overridable procedures never walks this graph. -/
def selectedProviders (p : Checked) (named : List (ProcInstance × String)) :
    Result (Std.HashMap String (List String)) := do
  if p.methods.isEmpty then return {}
  let procedures := p.proceduresByName
  let families := named.foldl (init := ({} : Std.HashMap String (List (List Ty × String)))) fun idx (i,n) =>
    idx.alter i.name fun old => some ((i.types,n) :: old.getD [])
  let mut callers : Std.HashMap String (List String) := {}
  let mut facts : Std.HashMap String (List String) := {}
  let mut work := []
  for (i,name) in named do
    let mut own := []
    for call in ← procedures[i.name]!.calleesAt i.types do
      let chosen ← p.selectMethod call
      let callee := ((families.getD chosen.name []).lookup chosen.types).get!
      callers := callers.alter callee fun old => some (name :: old.getD [])
      if call != chosen then own := workerSymbol p.records procedures[chosen.name]! chosen :: own
    unless own.isEmpty do
      facts := facts.insert name own.eraseDups
      work := name :: work
  while !work.isEmpty do
    let child := work.head!
    work := work.tail!
    for caller in callers.getD child [] do
      let old := facts.getD caller []
      let extra := (facts.getD child []).filter (!old.contains ·)
      unless extra.isEmpty do
        facts := facts.insert caller (extra ++ old)
        work := caller :: work
  return facts

def scalarPermissions (p : Checked) (q : CheckedProc) : List Nat :=
  q.decl.args.zipIdx.filterMap fun (s,i) =>
    if s.live && s.ty.isScalar && ScalarInputs.acceptsReadOnly p q i then some i else none

def calls (q : CheckedProc) := (q.callSites.toOption.getD []).map Prod.fst

/-- These native calling-convention properties must hold through nested and
    recursive calls. Use reverse edges and propagate only newly added bits. -/
def environment (p : Checked) : Std.HashMap String Nat := Id.run do
  let mut flags := {}
  let mut callers : Std.HashMap String (List String) := {}
  let mut pending := []
  for q in p.procs do
    let mut mask := if Parallel.hasGate q || q.decl.threadSafeForeign then 4 else 0
    if let some (.linked w) := q.decl.nativeLeaf then
      mask := mask ||| (if w.banks then 1 else 0) ||| (if w.fp then 2 else 0) ||| (if w.parallel then 4 else 0)
    for ins in q.code do
      match ins with
      | .step (.alloc ..) .. | .step (.fromWords ..) .. | .step (.reserve ..) .. | .step (.move ..) ..
      | .step (.bank (.save ..)) .. | .step (.bank (.restore ..)) .. | .step (.bank .cleanup) .. =>
        mask := mask ||| 1
      | .step (.bank _) .. | .step .choice .. | .step (.protocol _) .. => mask := mask ||| 8
      | .step (.scalar _ op) .. => if op.arithmetic then mask := mask ||| 2
      | _ => pure ()
    if q.decl.nativeLeaf matches some (.ambient _) then mask := mask ||| 2
    flags := flags.insert q.decl.name mask
    if mask != 0 then pending := q.decl.name :: pending
    for n in calls q do callers := callers.alter n fun xs => some (q.decl.name :: xs.getD [])
  repeat
    let n :: rest := pending | break
    pending := rest
    for c in callers.getD n [] do
      let old := flags.getD c 0
      let new := old ||| flags.getD n 0
      if new != old then
        flags := flags.insert c new
        pending := c :: pending
  return flags


/-- Host trust follows each reachable foreign/assembly provider into opaque packages. -/
def originGrants (p : Checked) : Result (Std.HashMap String (List String)) := do
  let allocators := StorageAllocator.required p.records
  let hasAllocators := p.records.any (·.allocator.isSome)
  let mut result := {}
  let mut callers : Std.HashMap String (List String) := {}
  let mut work := []
  for q in p.procs do
    let grants := match q.decl.nativeLeaf with
      | some (.assembly _) => ["asm:" ++ q.decl.origin]
      | some (.external _) | some (.indirect _) | some (.ambient _) => [q.decl.origin]
      | some (.linked w) => w.grants
      | none => []
    let storage ← if hasAllocators then allocators (q.decl.slots.map (·.ty)) else pure []
    let grants := (grants ++ storage.map (·.1.origin)).eraseDups
    if !grants.isEmpty then
      result := result.insert q.decl.name grants
      work := q.decl.name :: work
    for n in calls q do callers := callers.alter n fun xs => some (q.decl.name :: xs.getD [])
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    for caller in callers.getD n [] do
      let old : List String := result.getD caller []
      let more := (result.getD n []).filter (!old.contains ·)
      if !more.isEmpty then
        result := result.insert caller (more ++ old)
        work := caller :: work
  return result

end Vive.Compiler.Package
