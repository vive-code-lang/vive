-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Query
import Vive.Core.Reference.Library.WordMap.Reader
import Vive.Core.Reference.Library.Adapter.Partition

/-! Certify the caller-visible results of the selected public map queries,
    including the tag, the saved key, owner or reference, and all memory. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Inspect
open Adapter

def Status.all : List Status := [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
theorem Status.covers (s : Status) : s ∈ Status.all := by
  obtain ⟨found,empty⟩ := s
  cases found <;> cases empty <;> decide

def input (q : Query) := if q.views then view else owner.symbol
def arguments (q : Query) : Frame :=
  if q.keyed then #[input q,register .key,.vacant,.vacant] else #[input q,.vacant,.vacant]

def flag (b : Bool) := literal (if b then 1 else 0)

private def payload (q : Query) (s : Status) := match q with
  | .len => register .count
  | .capacity => register .capacity
  | .isEmpty => flag s.empty
  | .get => if s.found then register .value else literal 0
  | .contains => flag s.found
  | .release => literal 0

private def output (q : Query) (s : Status) : Frame :=
  let map := if q = .release then .vacant else input q
  let tag := flag (q == .get && !s.found)
  if q.keyed then #[map,register .key,tag,payload q s] else #[map,tag,payload q s]

private def state (q : Query) := if q = .release then 1 else 0

private theorem args (d : Sample s) : (env d).slots (arguments q) = q.args d.table d.key := by
  cases q <;> rfl

private theorem result (d : Sample s) : (env d).slots (output q s) = q.result d.table d.key := by
  cases q <;> try rfl
  case isEmpty =>
    unfold output payload Query.result Query.answer
    rw [←d.empty]
    by_cases h : d.table.len = 0 <;> simp only [h,decide_true,decide_false,↓reduceIte] <;> rfl
  case get | contains =>
    unfold output payload Query.result Query.answer
    rw [d.lookup]
    cases s.found <;> rfl

private theorem effect {q : Query} (d : Sample s) : (env d).memory (state q) = q.final d.table d.mem := by
  cases q <;> rfl

def status (t : Table) (key : UInt64) : Status := ⟨(t.get key).isSome,decide (t.len = 0)⟩
def sample (t : Table) (v : t.Valid) (key : UInt64) (policy : RunPolicy) (mem : Memory) : Sample (status t key) :=
  ⟨t,v,key,(t.get key).getD 0,by unfold status; cases t.get key <;> rfl,rfl,policy,mem⟩

private def Correct (p : Checked) (proc : CheckedProc) (q : Query) (s : Status) (n fuel : Nat) :=
  ∀ d : Sample s, d.table.depth d.key = n →
    Returns p d.policy fuel (Machine.frame proc (q.args d.table d.key)) d.mem true
      (q.result d.table d.key) (q.final d.table d.mem)

private def validate [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Query) (s : Status) :
    Option (Plan (Correct p proc q s)) := do
  let cert ← (reader p s).check proc (arguments q) (output q s) true (final := state q)
  return ⟨cert.cost,fun _ _ bound d eq => by
    rw [←eq] at bound
    have run := (cert.executes d).extend bound
    rw [entry,args,result,effect] at run
    exact run⟩

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Query) : Option (Read p proc q) := do
  if h : q.signature proc then
    let plan ← Plan.partition Status.all Status.covers (validate p proc q)
    return ⟨h,plan.cost,fun t v k policy m =>
      plan.proves _ _ (Nat.le_refl _) _ (sample t v k policy m) rfl⟩
  none

end Inspect

end Vive.Core.Reference.Library.WordMap
