-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unseen
import Vive.Surface.Types

/-! The frontier carries the first referring source location for diagnostics.
    Identity includes the worker's access mode. Admission visits callees
    in breadth-first order and skips repeated keys. -/
namespace Vive.Surface.Concurrency

abbrev TaskCall := String × Site × String × Bool

namespace WorkerGraph

abbrev Key := String × Bool
abbrev Index := Std.HashMap String CheckedFunction
abbrev Seen := Std.HashSet Key
abbrev Check := TaskCall → CheckedFunction → Except String Unit

def index (m : CheckedModule) : Index := m.functions.foldl (fun lookup f => lookup.insert f.decl.name.text f) {}

def key (c : TaskCall) : Key := (c.1,c.2.2.2)

def missing (c : TaskCall) : Except String α :=
  failAt c.2.2.1 c.2.1 "S_UNSUPPORTED" s!"task worker '{c.1}' requires a closed Source body"

def caller (fn : CheckedFunction) (edit : Bool) (name : String) : TaskCall :=
  (name,fn.decl.name.toSite,fn.path,edit)

def enqueue (queue : Array TaskCall) (fn : CheckedFunction) (edit : Bool) :=
  fn.calls.foldl (fun todo n => todo.push (caller fn edit n)) queue

private def keys (table : Index) : List Key := table.keys.flatMap fun n => [(n,false),(n,true)]

private theorem valid_key {table : Index} {c : TaskCall} (found : table[c.1]? = some f) : key c ∈ keys table := by
  refine List.mem_flatMap.mpr ⟨c.1,?_,?_⟩
  · simp [Std.HashMap.mem_keys,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,found]
  · cases mode : c.2.2.2 <;> simp [key,mode]

/-- Advancing past a repeated key shortens the frontier. When a visit
    appends more calls, it consumes a fresh key from the finite index. -/
def walk (table : Index) (check : Check) (todo : Array TaskCall) (cursor : Nat) (seen : Seen) : Except String Seen :=
  if h : cursor < todo.size then
    let c := todo[cursor]
    if known : seen.contains (key c) then walk table check todo (cursor+1) seen
    else match hit : table[c.1]? with
      | none => missing c
      | some fn => do
        have _smaller := Analysis.unseen_insert_lt (valid_key hit) known
        check c fn
        walk table check (enqueue todo fn (key c).2) (cursor+1) (seen.insert (key c))
  else .ok seen
termination_by ((Analysis.unseen (keys table) seen).length,todo.size-cursor)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ _smaller

end WorkerGraph
end Vive.Surface.Concurrency
