-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types
import Vive.Analysis.ResultOrder

/-! Construct layouts for declared records and sums in dependency order.
    Each occurrence of a by-value aggregate contributes one incoming edge. -/
namespace Vive.Surface.Layout

def members (env : TypeEnv) (ty : Ty) : Array Ty :=
  if env.isRecord ty then (env.fields ty).map (·.2)
  else (env.alternatives ty).flatMap (·.2)

def leaves : Ty → Array Ty
  | .result a b => leaves a ++ leaves b
  | t => #[t]

structure Rejection where
  name : String
  code : String
  message : String

/-- The layout graph starts from the declared value types. Its cache is
    constructed in dependency order. -/
def valueTypes (env : TypeEnv) : TypeEnv := {
  domains := env.domains
  records := env.records
  sums := env.sums
  resources := env.resources
}

namespace Values

def names (types : TypeEnv) := types.records.keys ++ types.sums.keys

def children (types : TypeEnv) (name : String) := (members types (.named name)).flatMap leaves

def aggregate (types : TypeEnv) (ty : Ty) := types.isRecord ty || types.isOutcome ty

def leafError (name : String) : Ty → Rejection
  | .view .. => ⟨name,"S_TYPE","a borrowed view cannot be stored by value"⟩
  | .host .. => ⟨name,"S_UNSUPPORTED","a host descriptor cannot be stored by value"⟩
  | ty => ⟨name,"S_TYPE",s!"unknown type {ty}"⟩

abbrev Parents := Std.HashMap String (List String)
abbrev Counts := Std.HashMap String Nat

structure Queue where
  pending : Counts := {}
  ready : Array String := #[]

def Queue.schedule (q : Queue) (name : String) (remaining : Nat) : Queue :=
  ⟨q.pending.insert name remaining, if remaining == 0 then q.ready.push name else q.ready⟩

structure Index where
  parents : Parents := {}
  queue : Queue := {}

def edge (types : TypeEnv) (name : String) (acc : Parents × Nat) (ty : Ty) :
    Except Rejection (Parents × Nat) :=
  if aggregate types ty then
    .ok (acc.1.alter ty.spelling (fun ps => some (name :: ps.getD [])), acc.2 + 1)
  else if types.isScalar ty || types.isResource ty then .ok acc
  else .error (leafError name ty)

def declare (types : TypeEnv) (idx : Index) (name : String) : Except Rejection Index := do
  let (parents,edges) ← (children types name).foldlM (edge types name) (idx.parents,0)
  return ⟨parents,idx.queue.schedule name edges⟩

def index (types : TypeEnv) := (names types).foldlM (declare types) {}

/-- A product stores every field. An alternative needs only the selected
    payload, padded to the largest arm. Linear records use one Core place. -/
def measure (env : TypeEnv) (name : String) : ValueLayout :=
  let t := Ty.named name
  let record := env.isRecord t
  let fields := members env t
  let positions := if record then #[fields] else (env.alternatives t).map (·.2)
  let owners := positions.foldl (fun prev arm =>
    max prev (arm.foldl (fun acc field => acc + env.ownerCount field) 0)) 0
  let width := if record && owners > 0 then 1 else env.width t
  let hasRecord := record || fields.any env.hasRecord
  {width,owners,hasRecord}

def install (env : TypeEnv) (name : String) : TypeEnv :=
  {env with layouts := env.layouts.insert name (measure env name)}

def Queue.notify (q : Queue) (parent : String) : Queue :=
  q.schedule parent (q.pending[parent]! - 1)

def Queue.release (q : Queue) (parents : Parents) (name : String) : Queue :=
  (parents.getD name []).foldl Queue.notify q

/-- Report the first unresolved name in the same table order as indexing. -/
def finish (pending : Counts) (layouts : LayoutTable) : Except String LayoutTable := do
  pending.foldM (fun _ name _ => if layouts.contains name then pure () else throw name) ()
  return layouts

open scoped Vive.Analysis.ResultOrder in
def run (parents : Parents) (env : TypeEnv) (q : Queue) (i : Nat) : Except String LayoutTable :=
  if h : i < q.ready.size then
    let name := q.ready[i]
    run parents (install env name) (q.release parents name) (i + 1)
  else finish q.pending env.layouts
partial_fixpoint

def cycleError (name : String) : Rejection :=
  ⟨name,"S_TYPE","cyclic by-value fields have no finite layout"⟩

end Values

def layoutValues (input : TypeEnv) : Except Rejection LayoutTable := do
  let types := valueTypes input
  let idx ← Values.index types
  match Values.run idx.parents types idx.queue 0 with
  | .ok layouts => return layouts
  | .error name => throw (Values.cycleError name)

end Vive.Surface.Layout
