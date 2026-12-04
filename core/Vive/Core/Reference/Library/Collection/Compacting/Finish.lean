-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Compaction.Finish
import Vive.Core.Reference.Library.Collection.Mutation.Reader
import Vive.Core.Reference.Library.Collection.Delegate

/-! Complete a cursor at any point, preserving its allocation
    and exactly its kept prefix plus unread suffix. The bound
    is linear in the number of unread residents. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

abbrev Cursor := Core.Compaction Value
structure Request where
  cap : Nat
  cursor : Cursor
  policy : RunPolicy
  mem : Memory
def state (r : Request) := Value.compact r.cap r.cursor
def result (r : Request) := Value.buffer r.cap r.cursor.finish
def finish (r : Request) : Adapter.Call :=
  ⟨#[some (state r),none],r.mem,r.policy,r.cursor.pending.size,true,#[none,some (result r)],r.mem⟩
def checked (c : Library.Compaction.Finish.Certificate q) : Adapter.Implementation finish p q where
  cost := ⟨4,2⟩
  executes r := by
    let n := 4+2*r.cursor.pending.size
    have le : Core.Compaction.Finish.cost r.cursor ≤ n := by
      unfold Core.Compaction.Finish.cost n; split <;> omega
    have h := c.exact (p:=p) (policy:=r.policy) (m:=r.mem) (cap:=r.cap) r.cursor n
    rw [if_pos le] at h
    exact ⟨_,h,rfl⟩
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :=
  (Library.Compaction.Finish.certify? q).map (fun c => checked (p:=p) c.down)
def load (v : Value) : Nat × Cursor := match v with | .compact n c => (n,c) | _ => default
def work (src : Term) (r : Input) := (load (value r src)).2.pending.size
def request (src : Term) (r : Input) (m : Memory) : Request :=
  let t := load (value r src)
  ⟨t.1,t.2,r.policy,m⟩
def closing (src : Term) : Mutation.Request := ⟨.closeCursor,capture src,0,.bits 0⟩
def ready (src : Term) := (closing src).removed
theorem inputs (t : Mutation.shape (capture src)=some .compact) (r : Input) (m : Memory) :
    state (request src r m)=value r src ∧ result (request src r m)=value r (ready src) := by
  have h := Mutation.shaped r _ t
  rw [captured] at h
  have a : ∃ n c,value r src=Value.compact n c := by
    cases e : value r src <;> simp [e,Mutation.form] at h ⊢
  obtain ⟨n,c,e⟩ := a
  have val : value r (ready src)=(Mutation.Edit.closeCursor.perform ((capture src).value r) 0 (.word 0)).item := rfl
  rw [val,captured,request,e]
  exact ⟨rfl,rfl⟩
end Compacting

end Vive.Core.Reference.Library.Collection
