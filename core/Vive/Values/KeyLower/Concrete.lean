import Vive.Values.KeyProcedures
import Vive.Values.KeyLower.Clone

namespace Vive.Values.KeyLower

/-- A program reconstructed only from already-checked bodies and the key
    library. Its closed constructor separates rechecking these internal
    frames from accepting an untrusted source program. -/
structure ConcreteImage where
  private mk ::
  program : Program
  named : List (ProcInstance × String)
  privateNames : _root_.Std.HashSet String
  keyName : Keys.Kind → Ty → String

private def freshPrefix (entry : String) : String := Id.run do
  let mut stem := "__vive_"
  while entry.startsWith stem do stem := stem ++ "_"
  return stem

private def kindName : Keys.Kind → String
  | .foldRef => "fold_ref" | .hashRef => "hash_ref"
  | .fold => "fold" | .hash => "hash" | .equal => "equal" | .compare => "compare" | .compareRef => "compare_ref" | .equalRef => "equal_ref"

def ConcreteImage.build (p : Checked) (entry : String) (all : List ProcInstance)
    (requests : List (Keys.Kind × Ty)) : Result ConcreteImage := do
  let stem := freshPrefix entry
  let nameAt := fun (index : Nat) => stem ++ "proc_" ++ toString index
  let named := all.mapIdx fun index inst =>
    (inst, if inst == ⟨entry, []⟩ then entry else nameAt index)
  let types := (requests.map Prod.snd).eraseDups
  let keyName := fun kind t => stem ++ kindName kind ++ "_" ++ toString (types.idxOf t)
  let procs ← named.mapM fun (inst, symbol) => clone p named nameAt inst symbol keyName
  let derived ← Keys.generate p.records requests keyName (fun n => stem ++ "lib_" ++ n)
  -- Each cloned call already names its checked target. Its fresh concrete
  -- symbol must link even when its private implementation came from another
  -- module. Keep lexical origins for field access and private foreign grants.
  let privateNames : _root_.Std.HashSet String := procs.foldl (fun names d =>
    if d.isPrivate && d.foreignSymbol.isNone then names.insert d.name else names) {}
  let linked := procs.map fun d =>
    if d.isPrivate && d.foreignSymbol.isNone then {d with isPrivate := false} else d
  return ⟨{records := p.records, procs := linked ++ derived}, named, privateNames, keyName⟩

end Vive.Values.KeyLower
