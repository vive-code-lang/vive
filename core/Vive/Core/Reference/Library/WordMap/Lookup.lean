-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Candidate
import Vive.Core.Reference.Library.Adapter.Structure

/-! Queries, writes and removals share one proof of the borrowed bucket
    probe. Each reader names its symbolic slots and supplies the same
    table invariant. The surrounding adapters are checked as written. -/
namespace Vive.Core.Reference.Library.WordMap
open Adapter

structure Lookup (W S : Type) where
  cells : S
  mask : W
  key : W
  hash : W
  cursor : W
  value : Payload W S

namespace Lookup
variable {W S I : Type} (l : Lookup W S)

private def frame (hash pos item : Symbol W (Payload W S)) : Structured W S :=
  #[.object (.ref (.atom l.cells)),.word (.ref l.mask),.object (.ref (.word (.ref l.key))),hash,pos,item]

def args := l.frame .vacant .vacant .vacant
def result (found : Bool) :=
  let pair := Payload.tuple [.word (.ref l.hash),.word (.ref l.key),l.value]
  l.frame (.word (.ref l.hash)) (.word (.ref l.cursor)) (if found then .object (.ref pair) else .vacant)

/-- The input and both exits describe the same table and key.
    The caller's work measure bounds the number of skipped buckets. -/
def Describes (e : Env W (Payload W S)) (found : Bool) : Prop :=
  ∃ (t : Table) (k : UInt64) (read : Pair → Value), t.Valid ∧ t.depth k ≤ e.units ∧
    e.slots l.args = Candidate.args read t k ∧ (t.get k).isSome = found ∧
    e.slots (l.result found) = Candidate.result read t k

def worker? [DecidableEq Instr] [DecidableEq W] [DecidableEq S]
    {e : World I W (Payload W S)} (p : Checked) (model : ∀ x, l.Describes (e x) found) :
    Summarize e p := fun proc inputs m => do
  if match_ : inputs = l.args then
    let c ← Candidate.certify? p proc
    return ⟨found,l.result found,m,⟨20,6⟩,false,fun x => by
      obtain ⟨t,k,read,valid,bound,input,hit,output⟩ := model x
      simp only [entry,match_,input,output,Cost.bound]
      rw [←hit]
      exact (c.probe valid).extend (by omega),by intro h; contradiction⟩
  none

end Lookup
end Vive.Core.Reference.Library.WordMap
