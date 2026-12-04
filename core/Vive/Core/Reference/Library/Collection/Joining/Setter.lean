-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Frame

/-! The pending slot owns one unit of capacity. A put
    transfers one clone, decrements the remaining count
    and advances the active row or separator index. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining

namespace Plan
def row := arg "row"
def col := arg "index"
def offset := arg "offset"
def n := arg "remaining"
def gap := arg "gap"
def roots (m : Bool) := wire m (object "rows") (object "sep")
def state (m : Bool) (dst : Term) (i j left : Scalar) := fields m tuple dst (bits row) (bits i) (bits j) (bits left) (bits gap)
def token (m : Bool) := state m Cloning.Build.dest col offset n
def update (m shift : Bool) :=
  state m Cloning.Build.packed.revised (if shift then col else col+1) (if shift then offset+1 else offset) (n-1)
def args (m : Bool) := roots m [token m,none]
def put (m : Bool) : Contract :=
  let before := roots m [token m,Cloning.Build.item,none]
  let after := fun b => success (roots m [none,none,update m b])
  let ok := if m then Adapter.Diagram.branch (Question.cmp .eq gap 0) (after false) (after true) else after false
  ⟨before,.branch (.edit Cloning.Build.packed) ok (refuse before)⟩
def retry (m : Bool) : Contract := ⟨args m,success (roots m [none,token m])⟩
def finish (m early : Bool) : Contract :=
  let ok := success (roots m [none,Cloning.Build.dest])
  ⟨args m,if early then ok else .branch (.cmp .eq n 0) ok (refuse (args m))⟩
end Plan
namespace State
variable {m : Bool} (s : State m)
def plan (item : Value := .word 0) : Input where
  store k := match k.kind with | .buffer => (s.src.total m,s.items.toArray) | f => Store.blank f
  object k := if k="rows" then s.src.rows.value else if k="sep" then Store.slice s.src.sep else item
  scalar k := (if k="row" then s.cur.row else if k="index" then s.cur.index else if k="offset" then s.cur.offset s.src
    else if k="gap" then s.cur.gap else s.n).toUInt64
  policy := s.src.rows.policy
  mem := s.src.after m
private theorem tok (v) : value (s.plan v) (Plan.token m)=s.token := by cases m <;> rfl
theorem retried : (Plan.retry m).spec s.plan=s.retry := by cases m <;> rfl
private theorem count (v) : index (s.plan v) Plan.n=s.n := UInt64.toNat_ofNat_of_lt' s.fit
private theorem empty (v) : Question.test (s.plan v) (.cmp .eq Plan.n 0)=(!decide s.live) := by
  rw [Laws.eq,count,Laws.atZero]
  by_cases ok : s.cur.unread=[] <;> simp [n,live,ok]
theorem closed (early : Bool) : (Plan.finish m early).spec s.plan=s.finish early := by
  cases early
  · simp only [Plan.finish,Contract.spec,Contract.answer,Bool.false_eq_true,↓reduceIte,Adapter.Diagram.eval,empty,finish,Bool.false_or]
    cases m <;> cases decide s.live <;> rfl
  · cases m <;> rfl
private theorem count_ (ready : s.cur.ready) (v) : (s.put v ready).n+1=s.n := by
  change s.cur.bump.unread.length+1=s.cur.unread.length
  rw [s.cur.split ready];rfl
private theorem packed (ready : s.cur.ready) (v) :
    Cloning.Build.packed.result (s.plan v)=Mutation.return_ (s.put v ready).vector := by
  have fit : ¬s.items.toArray.size≥s.src.total m := by
    have := s.length
    have a := count_ s ready v
    unfold n at a
    simp only [List.size_toArray];omega
  change Mutation.Edit.push.perform s.vector 0 v=_
  simp only [Mutation.Edit.perform,vector,Request.vector,fit,↓reduceIte,put]
  simp
private theorem gap_ (v) : Question.test (s.plan v) (.cmp .eq Plan.gap 0)=(!s.cur.place.gap) := by
  change (s.cur.gap.toUInt64==0)=_
  unfold Cursor.gap; cases s.cur.place.gap <;> rfl
private theorem unpaired (ready : s.cur.ready) : s.cur.place.gap → m=true := by
  have block := s.cur.onBlock s.valid (by intro h; simp [Cursor.ready,Cursor.here,h] at ready)
  have aux {p : Place} {vs : List Value} (h : Segment s.src m p vs) : p.gap → m=true := by
    cases h with
    | row => intro e; contradiction
    | gap j _ _ => exact fun _=>j
  exact aux block
private theorem placed (v) (ready : s.cur.ready) :
    value (s.plan v) (Plan.update m s.cur.place.gap)=(s.put v ready).token := by
  have vec : value (s.plan v) Cloning.Build.packed.revised=(s.put v ready).vector := by
    change (Cloning.Build.packed.result _).table=_;rw [packed s ready v];rfl
  have n' : evaluate (s.plan v) (Plan.n-1)=(s.put v ready).n.toUInt64 := by
    change s.n.toUInt64-1=_
    rw [←s.count_ ready v];simp
  have i : evaluate (s.plan v) (if s.cur.place.gap then Plan.col else Plan.col+1)=s.cur.bump.index.toUInt64 := by
    have add : evaluate (s.plan v) (Plan.col+1)=(s.cur.index+1).toUInt64 := by change s.cur.index.toUInt64+1=_;simp
    have id : evaluate (s.plan v) Plan.col=s.cur.index.toUInt64 := rfl
    cases h : s.cur.place.gap <;> simp [Cursor.index,Cursor.bump,h,id,add]
  have o : evaluate (s.plan v) (if s.cur.place.gap then Plan.offset+1 else Plan.offset)=(s.cur.bump.offset s.src).toUInt64 := by
    have add : evaluate (s.plan v) (Plan.offset+1)=(s.cur.offset s.src+1).toUInt64 := by change (s.cur.offset s.src).toUInt64+1=_;simp
    have id : evaluate (s.plan v) Plan.offset=(s.cur.offset s.src).toUInt64 := rfl
    cases h : s.cur.place.gap <;> simp [Cursor.offset,Cursor.bump,Cursor.row,h,id,add]
  unfold Plan.update Plan.state token Cursor.state
  cases m <;> simp only [fields,Bool.false_eq_true,↓reduceIte,Iterator.tuple_value,List.map_cons,List.map_nil,Laws.evalBits,i,o,vec,n'] <;> rfl
theorem filled (ready : s.cur.ready) (v) : (Plan.put m).spec (s.plan v)=s.store v ready := by
  have test : Question.test (s.plan v) (.edit Cloning.Build.packed) := by
    change (Cloning.Build.packed.result _).ok=true;rw [packed s ready v];rfl
  have a := s.placed v ready
  have u := s.unpaired ready
  unfold Plan.put Contract.spec Contract.answer
  cases m <;> cases e : s.cur.place.gap
  all_goals first | exact Bool.noConfusion (u e) | skip
  all_goals rw [e] at a
  all_goals simp only [Bool.false_eq_true,↓reduceIte,Adapter.Diagram.eval,test,gap_,e,Bool.not_true,Bool.not_false,success,Plan.roots,wire,List.nil_append,List.cons_append,interpret,List.map_cons,Option.map,a]
  all_goals rfl
end State
def finish (m e : Bool) (s : State m) := s.finish e
def retry? (m : Bool) := Delegate.lift (State.retry (m:=m)) (fun s=>s.plan) State.retried
def finish? (m e : Bool) := Delegate.lift (finish m e) (fun s=>s.plan) (fun s=>s.closed e)
def store? (m : Bool) := Delegate.lift (Visit.spec (m:=m)) (fun v=>v.slot.plan v.item) (fun v=>v.slot.filled v.ready v.item)
end Joining

end Vive.Core.Reference.Library.Collection
