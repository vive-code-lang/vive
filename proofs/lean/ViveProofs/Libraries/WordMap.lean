-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Module
import ViveProofs.Libraries.WordMap.Init
import ViveProofs.Libraries.WordMap.Clear
import ViveProofs.Libraries.WordMap.Size
import ViveProofs.Libraries.WordMap.Write
import ViveProofs.Libraries.WordMap.Remove
import ViveProofs.Libraries.WordMap.Iteration
import Vive.Core.Reference.Library.WordMap.Read

/-! S-LIBRARY-032 and S-LIBRARY-035. The map retains its nominal
    types, including the declared parameter modes and finalizer. The
    concrete selected queries refine lookup in the stored key/value pairs. -/
namespace ViveProofs.Libraries.WordMap
open Vive.Core Reference Library.WordMap

def declaration (q : Query) : Contract where
  parameters :=
    let mode := if q.views then .view else if q = .release then .take else .edit
    [(mode,named "Map")] ++ if q.keyed then [(.value,named "Key")] else []
  result := match q with
    | .len | .capacity => .result (named "Count") (named "Refused")
    | .contains | .isEmpty => .result (.named "Bool") (named "Refused")
    | .get => .result (named "Value") (named "Empty")
    | .release => .result (named "Done") (named "Done")

abbrev Certificate (s : Supplied.Snapshot) (root : String) (q : Query) :=
  Implementation s root (declaration q) (fun p proc => Read p proc q)

def inspect (t : Supplied.Translation s root) (q : Query) : Result (Certificate s root q) :=
  implement t q.name (declaration q) fun p proc => Inspect.certify? p proc q

def certify (s : Supplied.Snapshot) (root : String) (q : Query) : Result (Certificate s root q) := do
  inspect (← Supplied.certify s root) q

/-- The query terminates with exactly the public tag, payload and owner
    slots in `Query.result`. Lookup agrees with the unique stored pair,
    including when its value is zero. The result holds for both the
    expanded source and the selected serial Reference runner. -/
theorem Certificate.read (c : Certificate s root q) (t : Table) (v : t.Valid) (k : UInt64) :
    ResultAt c.entry policy (c.worker.cost.bound (t.depth k)) (q.args t k) m true
      (q.result t k) (q.final t m) ∧
    (∀ value, t.get k = some value ↔ ∃ i, t.at? i = some ⟨k,value⟩) :=
  ⟨c.entry.resultAt (c.worker.executes t v k policy m),fun _ => v.unique.lookup⟩


/-- Every public function of the concrete word-map module. -/
inductive Member
  | init | query (q : Query) | clear | size (q : Size.Operation) | write (q : Write.Operation)
  | remove (q : Remove.Operation) | iteration (q : Iteration.Operation)
  deriving DecidableEq, Repr

def Member.name : Member → String
  | .init => "init" | .clear => "clear" | .query q => q.name
  | .size q => q.name | .write q => q.name | .remove q => q.name | .iteration q => q.name

def Member.all : List Member :=
  [.init,.clear] ++ Query.all.map .query ++ Size.Operation.all.map .size ++ Write.Operation.all.map .write ++
    Remove.Operation.all.map .remove ++ Iteration.Operation.all.map .iteration

theorem Member.covers (q : Member) : q ∈ Member.all := by
  cases q
  case init | clear => decide
  case query p | size p | write p | remove p => cases p <;> decide
  case iteration v => cases v <;> first | decide | (rename_i t; cases t <;> decide)

def Claim (s : Supplied.Snapshot) : Member → Type
  | .init => InitCertificate s "init"
  | .clear => ClearCertificate s "clear"
  | .query q => Certificate s q.name q
  | .size q => SizeCertificate s q.name q
  | .write q => WriteCertificate s q.name q
  | .remove q => RemoveCertificate s q.name q
  | .iteration q => IterationCertificate s q.name q

def spec : Interface Member where
  name := "std.hashmap"
  forwarding := true
  operations := Member.all
  covers := Member.covers
  root := Member.name
  Claim := Claim
  select
    | .init,t => inspectInit t
    | .clear,t => inspectClear t
    | .query q,t => inspect t q
    | .size q,t => inspectSize t q
    | .write q,t => inspectWrite t q
    | .remove q,t => inspectRemove t q
    | .iteration q,t => inspectIteration t q

/-- From the captured module and provider, prove an operation-specific
    contract for every parsed public function of std.hashmap. -/
def certifyModule (s : Supplied.Snapshot) := spec.certify s

end ViveProofs.Libraries.WordMap
