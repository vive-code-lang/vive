-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Within.Range

/-! The typed reserve contract supplies the allocated capacity
    and memory receipt for the actual extension worker. The
    direct copy consumes the same role at its original endpoints. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning
namespace Within

variable {r : Request} {p : Checked} {q : CheckedProc} (b : Reader p q)
local notation "m" => r.grant.mem
local notation "go" => run p r.policy q m
local notation "op" => runOp r.policy
def got (r : Request) := work r r.vector none none none
def left (r : Request) := work r r.vector none (word r.low) none
def right (r : Request) := work r r.vector none (word r.low) (word r.high)
def done (r : Request) := work r none r.begin_.token none none
private theorem low : op (got r) m (.set 6 (.reg 1))=.ok ⟨true,left r,m⟩ := rfl
private theorem high : op (left r) m (.set 7 (.reg 2))=.ok ⟨true,right r,m⟩ := rfl
private theorem pack : op (right r) m (.pack 3 [0,6,7])=.ok ⟨true,done r,m⟩ := rfl
private theorem build (b : Reader p q) (v : r.inRange) :
    Returns p r.policy 4 ⟨q,if r.grant.ok then 5 else 9,got r⟩ m r.grant.ok r.spec.out m := by
  cases ok : r.grant.ok
  · have ret_ : Returns p r.policy 1 ⟨q,9,got r⟩ m false r.spec.out m := by
      refine ⟨_,ret (b.shape.site 9),?_⟩
      have orig : r.vector=r.before := by unfold Request.vector;rw [r.refused v ok];rfl
      simp only [Request.spec,ok,Bool.false_eq_true,↓reduceIte,got,orig];rfl
    exact ret_.extend (by decide)
  · have ret_ : Returns p r.policy 1 ⟨q,8,done r⟩ m true r.spec.out m := by
      refine ⟨_,ret (b.shape.site 8),?_⟩
      simp only [Request.spec,ok,↓reduceIte];rfl
    exact ret_.before ((step (b.shape.site 5) low).trans ((step (b.shape.site 6) high).trans (step (b.shape.site 7) pack)))
def make (b : Reader p q) : Adapter.Implementation Request.spec p q where
  cost := ⟨b.reserve.cert.cost.fixed+9,0⟩
  executes r := by
    change Returns p r.policy (b.reserve.cert.cost.fixed+9) (Machine.frame q r.spec.args) r.mem r.grant.ok r.spec.out r.grant.mem
    by_cases h : r.inRange
    · have same : r.grant=Capacity.result r.request Opening.method := if_pos h
      let target := Opening.reserve r.request
      have pass : ([0,5].map fun i=>(ready r)[i]!).toArray=target.args := rfl
      have out : target.out=#[some r.vector,word r.width.toUInt64] := by unfold Request.vector; rw [same];rfl
      have restore : restoreArgs (moveArgs (ready r) [0,5]) [0,5] target.out=got r := by rw [out];rfl
      have end_ : Returns p r.policy 4 ⟨q,if target.ok then 5 else 9,got r⟩ target.final r.grant.ok r.spec.out r.grant.mem := by
        have tag : target.ok=r.grant.ok := by rw [same];rfl
        have state : target.final=r.grant.mem := by rw [same];rfl
        rw [tag,state];exact build b h
      have call_ := b.reserve.call (b.shape.site 4) pass (b.reserve.cert.executes r.request) (Nat.le_refl 2) restore end_
      exact call_.before (opened b h)
    · have eq : r.grant=Capacity.retained r.request false := if_neg h
      have refused := bad b h
      simp only [Request.spec,eq,Capacity.retained,Bool.false_eq_true,↓reduceIte]
      exact refused.extend (by omega)
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation Request.spec p q) := do
  let t ← Library.Worker.find? p q 4 (Opening.check? p)
  let c ← body? q (code t.name) 4
  return make ⟨t,c.down⟩

namespace Copy
def code (name : String) : List Instr := [
  .step (.call name [] [0,1,2,3] []) 1 4,.step (.unpack 3 [0,4,5]) 2 2,
  .step (.extendWithin 0 (.reg 4) (.reg 5)) 3 4,.ret true,.ret false]
abbrev Target (p : Checked) := Library.Worker p (Adapter.Implementation Request.spec p)
def result (r : Request) := Value.buffer r.grant.cap (r.data.items++r.chosen)
def args (r : Request) (v : Value) := #[some v,word r.low,word r.high]
def spec (r : Request) :=
  {r.spec with args:=args r r.before,out:=args r (if r.grant.ok then result r else r.before)}
def slots (r : Request) (dst scan a z : Option Value) := #[dst,word r.low,word r.high,scan,a,z]
def prepared (r : Request) := slots r r.before none none none
def resume (r : Request) := slots r none r.begin_.token none none
def open_ (r : Request) (v : Value) := slots r v none (word r.low) (word r.high)
private theorem unpack : op (resume r) m (.unpack 3 [0,4,5])=.ok ⟨true,open_ r r.vector,m⟩ := rfl
private theorem copy_ (h : r.grant.ok) :
    op (open_ r r.vector) m (.extendWithin 0 (.reg 4) (.reg 5))=.ok ⟨true,open_ r (result r),m⟩ := by
  let state := open_ r r.vector
  have a : readBuffer state 0=.ok (r.grant.cap,r.data.items) := rfl
  have lo : readArg state (.reg 4)=.ok r.low := rfl
  have hi : readArg state (.reg 5)=.ok r.high := rfl
  let v := (r.accepted h).1
  have copied : IndexedBuffer.extendWithin r.data.items r.grant.cap r.low.toNat r.high.toNat=some (r.data.items++r.chosen) :=
    if_pos ⟨v.1,v.2,r.full h⟩
  change op state _ _=_
  simp only [runOp,a,lo,hi,copied,bind,Except.bind,pure,Except.pure];rfl
def returned (r : Request) := if r.grant.ok then resume r else prepared r
private theorem continuation (c : Body q (code name) 3) :
    Returns p r.policy 3 ⟨q,if r.grant.ok then 1 else 4,returned r⟩ m r.grant.ok (spec r).out m := by
  simp only [returned,spec]
  cases h : r.grant.ok
  · have done_ : Returns p r.policy 1 ⟨q,4,prepared r⟩ m false (args r r.before) m := ⟨_,ret (c.site 4),rfl⟩
    exact done_.extend (by decide)
  · have done_ : Returns p r.policy 1 ⟨q,3,open_ r (result r)⟩ m true (args r (result r)) m := ⟨_,ret (c.site 3),rfl⟩
    exact done_.before ((step (c.site 1) unpack).trans (step (c.site 2) (copy_ h)))
private theorem restored (a b z v x : Option Value) :
    restoreArgs (moveArgs #[a,b,z,none,none,none] [0,1,2,3]) [0,1,2,3] #[v,b,z,x] =
      #[v,b,z,x,none,none] := by simp [restoreArgs,moveArgs,Array.set!,Array.setIfInBounds]
def build (t : Target p) (c : Body q (code t.name) 3) : Adapter.Implementation spec p q where
  cost := ⟨t.cert.cost.fixed+4,0⟩
  executes r := by
    let params := [0,1,2,3]
    have pass : (params.map fun i => (prepared r)[i]!).toArray=r.spec.args := rfl
    have fits : params.length≤r.spec.out.size := by simp only [Request.spec];cases r.grant.ok <;> exact Nat.le_refl 4
    have restore : restoreArgs (moveArgs (prepared r) params) params r.spec.out=returned r := by
      simp only [Request.spec,returned]; cases r.grant.ok
      · exact restored (some r.before) (word r.low) (word r.high) (some r.before) none
      · exact restored (some r.before) (word r.low) (word r.high) none (some r.begin_.token)
    change Returns _ _ (t.cert.cost.fixed+4) (Machine.frame q (args r r.before)) _ _ _ _
    rw [Machine.frame,entry_vacant_locals c.vacant]
    exact t.call (c.site 0) pass (t.cert.executes r) fits restore (continuation c)
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let t ← Library.Worker.find? p q 0 (Within.read? p)
  let c ← body? q (code t.name) 3
  return build t c.down
end Copy
end Within
end Cloning

end Vive.Core.Reference.Library.Collection
