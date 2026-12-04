import Vive.Core.KeyProcedures
import Vive.Core.KeyLower.Clone

namespace Vive.Core.KeyLower

/-- A program reconstructed only from already-checked bodies and the key
    library. Its closed constructor separates rechecking these internal
    frames from accepting an untrusted source program. -/
structure ConcreteImage where
  private mk ::
  program : Program
  named : List (ProcInstance × String)
  privateNames : _root_.Std.HashSet String
  excludedFaults : _root_.Std.HashSet String
  keyName : Keys.Kind → Ty → String

/-- The shortest underscore extension outside the entry's namespace. -/
@[irreducible] def freshPrefix (entry : String) : String :=
  let stem := "__vive_"
  if entry.startsWith stem then
    let suffix := entry.toList.drop stem.length
    stem ++ String.mk ('_' :: suffix.takeWhile (· == '_'))
  else stem

def keySymbol (entry : String) (requests : List (Keys.Kind × Ty)) : Keys.Kind → Ty → String :=
  let types := (requests.map Prod.snd).eraseDups
  let stem := freshPrefix entry
  fun kind t => stem ++ kind.name ++ "_" ++ toString (types.idxOf t)

def helperSymbol (entry : String) : String → String :=
  let stem := freshPrefix entry ++ "lib_"
  fun n => stem ++ n

/-- Shared package workers need a layout determined independently of
    the other exported roots. An image for executing an entry can
    account for the reachable workers' scheduling clocks. -/
inductive ImageLayout where
  | entry
  | shared

def ImageLayout.clock (mode : ImageLayout) (p : Checked) (named : List (ProcInstance × String)) :=
  match mode with
  | .entry => concurrent p named
  | .shared => false

def ConcreteImage.build (p : Checked) (entry : String) (all : List ProcInstance)
    (requests : List (Keys.Kind × Ty)) (layout : ImageLayout := .entry) : Result ConcreteImage := do
  let stem := freshPrefix entry ++ "proc_"
  let nameAt := fun (index : Nat) => stem ++ toString index
  let named := all.mapIdx fun index inst =>
    (inst, if inst == ⟨entry, []⟩ then entry else nameAt index)
  let keyName := keySymbol entry requests
  let clock := layout.clock p named
  let procs ← named.mapM fun (inst, symbol) => clone p named nameAt inst symbol keyName clock
  let derived ← Keys.generate p.records requests keyName (helperSymbol entry)
  -- Each cloned call already names its checked target. Its fresh concrete
  -- symbol must link even when its private implementation came from another
  -- module, including when its checked body was packaged as a linked worker.
  -- Source foreign grants and their lexical origins remain private.
  let privateNames : _root_.Std.HashSet String := procs.foldl (fun names d =>
    if d.isPrivate && (d.nativeLeaf.isNone || d.nativeLeaf matches some (.linked _)) then
      names.insert d.name else names) {}
  let linked := procs.map fun d =>
    if privateNames.contains d.name then {d with isPrivate := false} else d
  let excluded := Std.HashSet.ofList ((p.procs.filter (·.excludesExplicitFault)).map (·.decl.name))
  let renamed := Std.HashSet.ofList (named.filterMap fun (inst, symbol) =>
    if excluded.contains inst.name then some symbol else none)
  return ⟨{records := p.records, procs := linked ++ derived}, named, privateNames, renamed, keyName⟩

end Vive.Core.KeyLower
