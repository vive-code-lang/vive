-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Query
import Vive.Core.Reference.Library.WordMap.Reader
import Vive.Core.Reference.Library.Adapter.Cases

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

def spec (q : Query) (x : KeyRequest) : Call :=
  ⟨q.args x.table x.key,x.mem,x.policy,x.table.depth x.key,true,q.result x.table x.key,q.final x.table x.mem⟩

def paths [DecidableEq Instr] (p : Checked) (q : Query) : Family (spec q) Status Mark Part p where
  all := Status.all
  covers := Status.covers
  input := Sample
  request _ x := ⟨x.table,x.valid,x.key,x.policy,x.mem⟩
  complete x := ⟨_,sample x.table x.valid x.key x.policy x.mem,rfl⟩
  world _ := env
  pattern s := ⟨arguments q,true,output q s,state q⟩
  meaning _ x := by simp only [Pattern.eval,args,result,effect]; rfl
  reader := reader p

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Query) : Option (Read p proc q) := do
  if h : q.signature proc then
    let c ← (paths p q).certify? proc
    return ⟨h,c.cost,fun t v k policy m => c.executes ⟨t,v,k,policy,m⟩⟩
  none

end Inspect

end Vive.Core.Reference.Library.WordMap
