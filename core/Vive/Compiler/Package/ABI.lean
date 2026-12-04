-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeSyntax
import Vive.Core.ScalarInputs
import Vive.Core.Instantiation
import Vive.Core.Parallel.Site
import Vive.Core.StorageAllocator
import Vive.Identifier
import Vive.Compiler.Package.Dependencies

namespace Vive.Compiler.Package
open Core

/-- A plain nominal descriptor contributes its declaring origin. Frame
    every other descriptor with its field count so nested declarations
    retain their own host and allocator identities. -/
def identityGroup (fields : List String) : List String :=
  let plain := match fields with | [name] => !name.startsWith "!" | _ => false
  if plain then fields else ("!" ++ toString fields.length) :: fields

def nominalIdentities (records : List Record) : Ty → List String
  | .named n ts =>
    let record := records.find? (·.name == n)
    let provider := (record.bind (·.hostBinding)).toList.flatMap fun h =>
      [h.typeIdentity,h.dropSymbol,toString h.size,toString h.alignment]
    let pool := (record.bind (·.allocator)).toList.flatMap fun a => [a.allocate, a.release]
    identityGroup ((record.map (·.origin)).toList ++ provider ++ pool) ++ ts.flatMap (fun ty => nominalIdentities records ty)
  | .array _ t | .view _ t | .destinations t | .destination t | .cell t | .buf t | .slots t | .slice t | .compact t | .ref t => nominalIdentities records t
  | _ => []
termination_by t => sizeOf t

abbrev workerPrefix := "vive_pkg_"

/-- Keep the source spelling as the ABI label for ordinary type names.
    Constructor tags and argument separators have distinct encodings
    when a programmatic declaration uses them as a nominal name. -/
def literalTag (name : String) : Bool :=
  !reservedTypeName name && name != "slice.str" && !name.isEmpty && !name.startsWith "!" &&
    !name.startsWith workerPrefix &&
    name.all fun c => !c.isWhitespace && c != ',' && c != '<' && c != '>'

def symbolEscape (tag : Char) (s : String) := "!".push tag ++ Identifier.component s

def symbolSpellings : Ty.Spellings := {
  integer := fun d => if d == .octet then symbolEscape 'i' "" else d.spelling
  nominal := fun n => if literalTag n then n else symbolEscape 'n' n
  parameter := fun n => symbolEscape 'v' n
  host := fun
    | .record n => symbolEscape 'h' n
    | .slice (.record n) => symbolEscape 's' n
    | h => h.spelling
}

def typeLabel := Ty.spell symbolSpellings

def typeComponents (records : List Record) (t : Ty) := typeLabel t :: nominalIdentities records t

def workerSymbol (records : List Record) (p : CheckedProc) (i : ProcInstance) (providers : List String := []) :=
  let types := i.types.flatMap (typeComponents records)
  workerPrefix ++ String.join ((p.decl.linkageOrigin.getD p.decl.origin :: i.name :: (types ++ providers)).map Vive.Identifier.component)

/-- Direct method bindings and selected callees of a typed worker. -/
def providerSite (p : Checked) (procedures : Std.HashMap String CheckedProc)
    (symbols : Std.HashMap ProcInstance String) (source : ProcInstance × String) :
    Result (Dependencies.Row (List String)) := do
  let (i,name) := source
  let calls ← procedures[i.name]!.calleesAt i.types
  let (callees,own) ← calls.foldlM (init := ([],[])) fun (callees,own) call => do
    let chosen ← p.selectMethod call
    let own := if call == chosen then own else workerSymbol p.records procedures[chosen.name]! chosen :: own
    return (symbols[chosen]! :: callees,own)
  return ⟨name,callees,own.eraseDups⟩

/-- Bindings selected by an instance participate in its linkage identity,
    including selections forwarded by another generic. The common case
    without overridable procedures never walks this graph. -/
def selectedProviders (p : Checked) (named : List (ProcInstance × String)) :
    Result (Std.HashMap String (List String)) := do
  if p.methods.isEmpty then return {}
  let procedures := p.proceduresByName
  let symbols := Std.HashMap.ofList named
  Dependencies.names.analyzeM named (providerSite p procedures symbols)

/-- On ordinary bodies, retained words already have a closed forwarding
    certificate. Specializations and published leaves need their own checks. -/
def scalarPermissions (p : Checked) (q : CheckedProc) (retained : List Nat := [])
    (ctx := ScalarInputs.Forwarding.indexed p) : List Nat :=
  let certified := if p.methods.isEmpty && q.decl.nativeLeaf.isNone then retained else []
  q.decl.args.zipIdx.filterMap fun (s,i) =>
    if s.live && s.ty.isScalar &&
        ((s.ty == .word && certified.contains i) || ScalarInputs.acceptsReadOnly p q i ctx) then some i else none

def calls (q : CheckedProc) := (q.callSites.toOption.getD []).map Prod.fst

/-- Per-instruction ABI requirements, before propagation to callers. -/
@[inline] def instructionFlag (arity : Nat) : Instr → Nat
  | .step op .. => if BankEffects.needsBank arity true true op then 1 else match op with
    | .bank _ | .choice | .protocol _ => 8
    -- Bit 1 requires a deterministic FP environment. Ambient leaves
    -- observe the caller's controls and retain their own origin grants.
    | .scalar _ scalar => if scalar.arithmetic then 2 else 0
    | _ => 0
  | _ => 0

@[inline] def providerFlags : Option NativeLeaf → Nat
  | some (.linked w) => (if w.banks then 1 else 0) ||| (if w.fp then 2 else 0) ||| (if w.parallel then 4 else 0)
  | _ => 0

def localFlags (q : CheckedProc) : Nat :=
  let parallel := if Parallel.hasGate q || q.decl.threadSafeForeign then 4 else 0
  let arity := q.decl.args.length
  q.code.foldl (fun mask ins =>
    let flag := instructionFlag arity ins
    if flag == 0 then mask else mask ||| flag) (parallel ||| providerFlags q.decl.nativeLeaf)

/-- A calling convention includes requirements of all nested calls. -/
def environment (p : Checked) : Std.HashMap String Nat :=
  Dependencies.flags.analyze p.procs fun q => ⟨q.decl.name,calls q,localFlags q⟩

abbrev AllocatorLookup := Option (List Ty → Result (List (Record × StorageAllocator)))

def grantSite (allocators : AllocatorLookup) (q : CheckedProc) : Result (Dependencies.Row (List String)) := do
  let grants := match q.decl.nativeLeaf with
    | some (.assembly _) => ["asm:" ++ q.decl.origin]
    | some (.external _) | some (.indirect _) | some (.ambient _) => [q.decl.origin]
    | some (.linked w) => w.grants
    | none => []
  let storage ← allocators.elim (pure []) fun selected => selected (q.decl.slots.map (·.ty))
  return ⟨q.decl.name,calls q,(grants ++ storage.map (·.1.origin)).eraseDups⟩

/-- An ABI exposes a set of provider grants. Its serialized order
    is independent of root traversal and dependency order. -/
def orderedGrants (names : List String) := names.mergeSort.eraseReps

def canonicalGrants (w : LinkedWorker) := {w with grants := orderedGrants w.grants}

/-- Host trust follows each reachable foreign/assembly provider into opaque packages. -/
def originGrants (p : Checked) : Result (Std.HashMap String (List String)) :=
  let allocators := StorageAllocator.required? p.records
  Dependencies.names.analyzeM p.procs (grantSite allocators)

end Vive.Compiler.Package
