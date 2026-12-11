import Vive.Core.Check
import Vive.Core.KeyLower.Symbols
import Vive.Core.KeyProcedures
import Vive.Core.KeyLower.Clone

namespace Vive.Core.KeyLower

/-- A program reconstructed only from already-checked bodies and the key
    library. Its closed constructor separates rechecking these internal
    frames from accepting an untrusted source program. -/
structure ConcreteImage where
  private mk ::
  program : Program
  symbols : InstanceNames
  privateNames : _root_.Std.HashSet String
  excludedFaults : _root_.Std.HashSet String
  keyName : Keys.Kind → Ty → String

/-- A checked call may select a private worker from another module. Make
    its concrete name linkable until pruning restores visibility. Indirect
    table slots retain their declaring module and its trust requirement. -/
def markPrivate (names : _root_.Std.HashSet String) (d : Proc) :=
  if d.isPrivate && (d.nativeLeaf matches none | some (.linked _) | some (.indirect _)) then
    names.insert d.name else names

/-- The concrete roots and callees in discovery order. -/
abbrev ConcreteImage.named (image : ConcreteImage) := image.symbols.entries

def ConcreteImage.build (p : Checked) (entry : String) (all : List ProcInstance)
    (requests : List (Keys.Kind × Ty)) (lookup : SourceLookup p := .indexed p) : Result ConcreteImage := do
  let nameAt := instanceSymbol entry
  let named := workerNames entry all
  let keyName := (KeyLookup.shared entry requests).val
  let plan := ClonePlan.build p named keyName lookup
  let procs ← named.mapM fun (inst, symbol) => clone plan nameAt inst symbol
  let derived ← Keys.generate p.records requests keyName (helperSymbol entry)
  let privateNames := procs.foldl markPrivate {}
  let linked := procs.map fun d =>
    if privateNames.contains d.name then {d with isPrivate := false} else d
  let excluded := Std.HashSet.ofList ((p.procs.filter (·.excludesExplicitFault)).map (·.decl.name))
  let renamed := Std.HashSet.ofList (named.filterMap fun (inst, symbol) =>
    if excluded.contains inst.name then some symbol else none)
  return ⟨{records := p.records, procs := linked ++ derived}, plan.symbols, privateNames, renamed, keyName⟩

theorem ConcreteImage.build_names (made : ConcreteImage.build p entry all req lookup = .ok image) :
    image.named = workerNames entry all := by
  obtain ⟨_,_,more⟩ := Result.bind_ok made
  obtain ⟨_,_,done⟩ := Result.bind_ok more
  cases done
  rfl

/-- Concrete instances retain the certified bounds of the checked bodies from
    which their instructions were rebuilt. User input cannot construct an image. -/
def ConcreteImage.recheck (image : ConcreteImage) : Result Checked :=
  Admission.checkBindings image.program true (fun unit _ _ => unit.checked) (excludedFaults := image.excludedFaults)

end Vive.Core.KeyLower
