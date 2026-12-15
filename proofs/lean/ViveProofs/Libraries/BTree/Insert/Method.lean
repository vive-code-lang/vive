-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Map.Put
import ViveProofs.Libraries.BTree.Insert.Set.Exchange

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort

inductive Method where
  | map (op : Map.Mode)
  | set (bit : Bool)
  | replace
  | vacant
  deriving DecidableEq

def methods : List Method := [.map .strict,.map .absent,.map .put,.set false,.set true,.replace,.vacant]

theorem Method.listed (x : Method) : x ∈ methods := by
  cases x with
  | map op => cases op <;> simp [methods]
  | set bit => cases bit <;> simp [methods]
  | replace | vacant => simp [methods]

def Method.name : Method → String
  | .map .strict => "btree_try_insert"
  | .map .absent => "btree_insert_if_absent"
  | .map .put => "btree_put"
  | .set false => "btree_set_try_insert"
  | .set true => "btree_set_insert_if_absent"
  | .replace => "btree_set_replace"
  | .vacant => "btree_vacant_insert"

def Method.Impl (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : Method → Type
  | .map op => Map.Layout p q k op
  | .set bit => Set.Layout p q k bit
  | .replace => Set.Replace.Layout p q k
  | .vacant => Vacant.Layout p q k

def Method.read (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : (op : Method) → Option (op.Impl p q k)
  | .map op => Map.inspect p q k op
  | .set bit => Set.inspect p q k bit
  | .replace => Set.Replace.inspect p q k
  | .vacant => Vacant.inspect p q k

/-- Ordinary calls accept any ready key. A vacant call takes
    the owning ticket at its original or reset location. -/
inductive Input (v : Arena) : Method → Type where
  | map (op : Map.Mode) (k val : Value) (key : v.projection.Ready k) : Input v (.map op)
  | set (bit : Bool) (k : Value) (key : v.projection.Ready k) : Input v (.set bit)
  | replace (k : Value) (key : v.projection.Ready k) : Input v .replace
  | vacant (x : Entry.Needle v) (a i : Nat) (val : Value) (saved : Vacant.Ticket x a i) : Input v .vacant

def Input.fields {v : Arena} : Input v op → Slots
  | .map method k val _ => Map.input method v k val
  | .set bit k _ => Set.input bit v k
  | .replace k _ => Set.Replace.input v k
  | .vacant x a i val _ => Vacant.input x a i val

def Input.result {v : Arena} (pol : RunPolicy) (m : Memory) : Input v op → Post
  | .map method k val _ => fun b ys after => ∃ x : Entry.Needle v, x.needle=k ∧ Map.post method x val pol m b ys after
  | .set bit k _ => fun b ys after => ∃ x : Entry.Needle v, x.needle=k ∧ Set.post bit x pol m b ys after
  | .replace k _ => fun b ys after => ∃ x : Entry.Needle v, x.needle=k ∧ Set.Replace.Result x pol m b ys after
  | .vacant x _ i val _ => Vacant.post x i val pol m

theorem insert {v : Arena} {op : Method} (g : op.Impl p q v.projection) (state : Available v) (call : Input v op) :
    Produces p pol (Machine.frame q call.fields) m (call.result pol m) := by
  cases call with
  | vacant _ _ _ val saved => exact Vacant.worker g saved val
  | map mode k val ready =>
    obtain ⟨x,rfl⟩ := Entry.Needle.chosen v k ready
    have run : Produces p pol (Machine.frame q (Map.input mode v x.needle val)) m (Map.post mode x val pol m) := by
      cases mode
      · exact Map.strict g x val state
      · exact Map.absent g x val state
      exact Map.put g x val state
    exact run.weaken fun _ _ _ h => ⟨x,rfl,h⟩
  | set bit k ready =>
    obtain ⟨x,rfl⟩ := Entry.Needle.chosen v k ready
    exact (Set.worker g x state).weaken fun _ _ _ h => ⟨x,rfl,h⟩
  | replace k ready =>
    obtain ⟨x,rfl⟩ := Entry.Needle.chosen v k ready
    exact (Set.Replace.worker g x state).weaken fun _ _ _ h => ⟨x,rfl,h⟩

end ViveProofs.Libraries.BTree.Insert
