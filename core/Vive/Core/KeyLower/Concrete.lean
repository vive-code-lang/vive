import Vive.Core.TypeLabel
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

/-- An independent link of a caller reaches only a subset of the key types.
    Give the same operation on the same type the same name in either image. -/
def keySymbol (entry : String) : Keys.Kind → Ty → String :=
  let stem := freshPrefix entry
  fun kind t => stem ++ "key_" ++ Identifier.sequence [kind.name, Naming.typeLabel t]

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

/-- A checked call may select a private worker from another module. Make
    its concrete name linkable until pruning restores visibility. Indirect
    table slots retain their declaring module and its trust requirement. -/
def markPrivate (names : _root_.Std.HashSet String) (d : Proc) :=
  if d.isPrivate && (d.nativeLeaf matches none | some (.linked _) | some (.indirect _)) then
    names.insert d.name else names

def ConcreteImage.build (p : Checked) (entry : String) (all : List ProcInstance)
    (requests : List (Keys.Kind × Ty)) (layout : ImageLayout := .entry) : Result ConcreteImage := do
  let stem := freshPrefix entry ++ "proc_"
  let nameAt := fun (index : Nat) => stem ++ toString index
  let named := all.mapIdx fun index inst =>
    (inst, if inst == ⟨entry, []⟩ then entry else nameAt index)
  let keyName := keySymbol entry
  let clock := layout.clock p named
  let procs ← named.mapM fun (inst, symbol) => clone p named nameAt inst symbol keyName clock
  let derived ← Keys.generate p.records requests keyName (helperSymbol entry)
  let privateNames := procs.foldl markPrivate {}
  let linked := procs.map fun d =>
    if privateNames.contains d.name then {d with isPrivate := false} else d
  let excluded := Std.HashSet.ofList ((p.procs.filter (·.excludesExplicitFault)).map (·.decl.name))
  let renamed := Std.HashSet.ofList (named.filterMap fun (inst, symbol) =>
    if excluded.contains inst.name then some symbol else none)
  return ⟨{records := p.records, procs := linked ++ derived}, named, privateNames, renamed, keyName⟩

end Vive.Core.KeyLower
