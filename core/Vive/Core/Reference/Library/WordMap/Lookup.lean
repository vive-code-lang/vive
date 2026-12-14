-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Candidate
import Vive.Core.Reference.Library.Adapter.Structure

/-! Queries, writes and removals name their symbolic slots. Each
    specialization follows the selected probe and returns the matching
    resident, which can be a different allocation from the query. -/
namespace Vive.Core.Reference.Library.WordMap
open Adapter Machine

namespace QueryKey
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]
private def view (key : K) := some (Value.reference (KeyForm.stored key))
def args (read : Pair K → Value) (t : Table K) (k : K) : Slots :=
  #[some (.reference (t.storage read)),word (mask t.width),view k,none,none,none]
def result (read : Pair K → Value) (t : Table K) (k : K) : Slots :=
  let x := selected t k
  #[some (.reference (t.storage read)),word (mask t.width),view k,word (KeyForm.hash x),word (t.cursor x).toUInt64,
    (t.get x).map fun v => Value.reference ((Pair.mk x v).record read)]

structure Certificate (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K] (p : Checked) (proc : CheckedProc) where
  cost : Cost
  probe : ∀ {policy m} {t : Table K} {k read}, valid t → Returns p policy (cost.bound (work t k))
    (Machine.frame proc (args read t k)) m (t.get (selected t k)).isSome (result read t k) m

class Reader (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K] where
  read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate K p q)
instance : Reader UInt64 where
  read? p q := do
    let c ← Candidate.certify? p q
    return ⟨⟨20,6⟩,fun v => c.probe v⟩
end QueryKey

structure Lookup (W S : Type) where
  cells : S
  mask : W
  query : Payload W S
  key : Payload W S
  hash : W
  cursor : W
  value : Payload W S

namespace Lookup
variable {W S I : Type} (l : Lookup W S)

private def frame (hash pos item : Symbol W (Payload W S)) : Structured W S :=
  #[.object (.ref (.atom l.cells)),.word (.ref l.mask),.object (.ref l.query),hash,pos,item]

def args := l.frame .vacant .vacant .vacant
def result (found : Bool) :=
  let pair := Payload.tuple [.word (.ref l.hash),l.key,l.value]
  l.frame (.word (.ref l.hash)) (.word (.ref l.cursor)) (if found then .object (.ref pair) else .vacant)

def Describes (e : Env W (Payload W S)) (found : Bool) (K : Type := UInt64) [KeyForm K] [DecidableEq K] [QueryKey K] : Prop :=
  ∃ (t : Table K) (k : K) (read : Pair K → Value), QueryKey.valid t ∧ QueryKey.work t k ≤ e.units ∧
    e.slots l.args=QueryKey.args read t k ∧ (t.get (QueryKey.selected t k)).isSome=found ∧
    e.slots (l.result found)=QueryKey.result read t k

def worker? [KeyForm K] [DecidableEq K] [QueryKey K] [QueryKey.Reader K] [DecidableEq Instr] [DecidableEq W] [DecidableEq S]
    {e : World I W (Payload W S)} (p : Checked) (model : ∀ x, l.Describes (e x) found K) :
    Summarize e p := fun proc inputs m => do
  if match_ : inputs=l.args then
    let c ← QueryKey.Reader.read? (K:=K) p proc
    return ⟨found,l.result found,m,c.cost,false,fun x => by
      obtain ⟨t,k,read,valid,bound,input,hit,output⟩ := model x
      simp only [entry,match_,input,output]
      rw [←hit]
      exact (c.probe valid).extend (c.cost.mono bound),by intro h;contradiction⟩
  none
end Lookup
end Vive.Core.Reference.Library.WordMap
