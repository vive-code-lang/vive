-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Open

/-! The logical index maps to its single wrapped bucket.
    On a valid query the open operation can always take
    the original resident from that bucket. -/
namespace Vive.Core.Reference.Library.Collection

namespace Ring

theorem wrapped (e : Input) (k : Kind) (v : Term) (l h : Scalar) :
    value e (Plan.wrap k v l h)=wrap k (value e v) (index e l) (index e h) := by
  cases k <;> simp [Plan.wrap,wrap,role,index,val]
namespace Request
variable (r : Request) (q : Query)
local notation "e" => r.input
local notation "atI" => Collection.index (r.input)
def sum := Plan.head+Plan.index_ q
def bucket_ := if r.ring.head+r.pos q<r.ring.cap then sum q else sum q-Plan.cap
private theorem from_ (p : r.proper q.kind) (a : r.active q) :
    atI (Plan.from_ q)=r.lower q := by
  have h := r.inside p a
  have len : r.len<2^64:=r.valid.fits.2.2
  cases q with
  | iter d =>
    cases d
    · change r.lo<r.len at h
      change atI (Plan.low+1)=_
      rw [Laws.add _ (by rw [low,Laws.atOne];omega),low,Laws.atOne];rfl
    · exact low _
  | index=>exact low _
  | run _=>exact low _
private theorem until_ (a : r.active q) : atI (Plan.until_ q)=r.upper q := by
  cases q with
  | iter d =>
    cases d
    · exact high _
    · change r.lo<r.hi at a
      change atI (Plan.high-1)=_
      rw [Laws.sub _ (by rw [high,Laws.atOne];omega),high,Laws.atOne];rfl
  | index=>exact high _
  | run _=>exact high _
private theorem index_ (p : r.proper q.kind) (a : r.active q) : atI (Plan.index_ q)=r.pos q := by
  have h := r.inside p a
  have len : r.len<2^64:=r.valid.fits.2.2
  cases q with
  | iter d=>cases d;exact low _;exact until_ r _ a
  | index=>exact ix _
  | run d=>
    cases d
    · exact ix _
    · change r.lo+r.at_<r.len at h
      change atI (Plan.low+Plan.ix)=_
      rw [Laws.add _ (by rw [low,ix];omega),low,ix];rfl
private theorem total (p : r.proper q.kind) (a : r.active q) : atI (sum q)=r.ring.head+r.pos q := by
  have k := r.valid.sum (r.inside p a)
  rw [sum,Laws.add _ (by rw [head,index_ _ _ p a];exact k),head,index_ _ _ p a]
private theorem bucket_index (p : r.proper q.kind) (a : r.active q) : atI (r.bucket_ q)=r.bucket q := by
  unfold bucket_ bucket Data.bucket Cycle.after
  by_cases h : r.ring.head+r.pos q<r.ring.cap
  · simp [h,total _ _ p a]
  · simp only [if_neg h]
    rw [Laws.sub _ (by rw [cap,total _ _ p a];omega),total _ _ p a,cap]
def edit (r : Request) (q) := Plan.remove (r.bucket_ q)
private theorem removed (p : r.proper q.kind) (a : r.active q) :
    (r.edit q).result e=Mutation.return_ (r.ring.remove (r.pos q)).storage (r.item q) := by
  have hit : (r.ring.cells[r.bucket q]?).join=some (r.item q) := r.valid.live _ (r.inside p a)
  change Mutation.Edit.vacate.perform (value e Plan.row) (atI (r.bucket_ q)) _=_
  rw [cells,bucket_index _ _ p a]
  simp only [Data.storage,Mutation.Edit.perform,hit];rfl
private theorem chosen (p : r.proper q.kind) (a : r.active q) :
    value e (Plan.hold q (r.bucket_ q))=r.hold q := by
  have v : value e (r.edit q).revised=(r.ring.remove (r.pos q)).storage := by
    change ((r.edit q).result e).table=_;rw [removed _ _ p a];rfl
  have pos : evaluate e (r.bucket_ q)=(r.bucket q).toUInt64 := by rw [←bucket_index _ _ p a];simp [Collection.index]
  unfold edit at v
  rw [Plan.hold,wrapped,from_ _ _ p a,until_ _ _ a]
  simp [Plan.entry,Plan.ring_,pos,v];rfl
private theorem condition (next no : Tree Outcome) (p : r.proper q.kind) :
    (Plan.check q (.branch (.cmp .lt (Plan.index_ q) Plan.len) next no) no).eval (Question.test e)=
      (if r.active q then next else no).eval (Question.test e) := by
  by_cases a : r.active q
  · have valid : Question.test e (.cmp .lt (Plan.index_ q) Plan.len) := by
      rw [Laws.lt,index_ _ _ p a,length];exact decide_eq_true (r.inside p a)
    rw [if_pos a]
    cases q with
    | index=>simp only [Plan.check,Adapter.Diagram.eval,valid,↓reduceIte]
    | iter b=>change r.lo<r.hi at a;simp [Plan.check,Adapter.Diagram.eval,a,valid]
    | run b=>cases b <;> simp only [active,Bool.false_eq_true,↓reduceIte] at a <;> simp [Plan.check,Adapter.Diagram.eval,a,valid]
  · rw [if_neg a]
    cases q with
    | index=>change ¬r.at_<r.len at a;simp [Plan.check,Adapter.Diagram.eval,Plan.index_,a]
    | iter b=>change ¬r.lo<r.hi at a;simp [Plan.check,Adapter.Diagram.eval,a]
    | run b=>cases b <;> simp only [active,Bool.false_eq_true,↓reduceIte] at a <;> simp [Plan.check,Adapter.Diagram.eval,a]
private theorem answer (p : r.proper q.kind) :
    (Plan.find q).answer e=(if r.active q then Plan.hit q (r.bucket_ q) else refuse (Plan.range q)).eval (Question.test e) := by
  unfold Plan.find Contract.answer
  rw [condition _ _ _ _ p]
  by_cases a : r.active q
  · simp only [if_pos a]
    have test : Question.test e (.edit (r.edit q)) := by change ((r.edit q).result e).ok=true;rw [removed _ _ p a];rfl
    have idx : atI (Plan.head+Plan.index_ q)=r.ring.head+r.pos q := total _ _ p a
    unfold edit bucket_ sum at test
    unfold bucket_ sum
    by_cases h : r.ring.head+r.pos q<r.ring.cap <;> simp only [h,↓reduceIte] at test <;>
      simp [Plan.bucket,Adapter.Diagram.eval,idx,←Nat.not_lt,h,test]
  · simp only [if_neg a]
private theorem fields (u v w : Option Term) :
    interpret e (args q u v w (bits Plan.ix))=
      (args q (u.map (value e)) (v.map (value e)) (w.map (value e)) (Value.word r.index)).toArray := by
  cases h : q.indexed <;> simp [interpret,args,h,at_]
private theorem input_ : interpret e (Plan.range q)=(args q (r.token q.kind) none none (Value.word r.index)).toArray := by
  rw [Plan.range,fields];simp [Option.map,wrapped,token]
theorem taken (p : r.proper q.kind) : (Plan.find q).spec e=r.spec q := by
  have a : (Plan.find q).input=Plan.range q := rfl
  by_cases h : r.active q
  · have old : value e (Plan.remove (r.bucket_ q)).removed=r.item q := by
      change ((r.edit q).result e).item=_;rw [removed _ _ p h];rfl
    simp only [Contract.spec,answer _ _ p,if_pos h,Plan.hit,success,Adapter.Diagram.eval,a,input_,fields,
      Option.map,chosen _ _ p h,old,spec];rfl
  · simp only [Contract.spec,answer _ _ p,if_neg h,refuse,Adapter.Diagram.eval,a,input_,spec];rfl

theorem borrowed : Plan.lookup.spec e = r.lookup := by
  have root : value e Plan.ring.ref = Value.reference r.ring.value := congrArg Value.reference r.ring_
  have index : value e (bits Plan.ix) = Value.word r.index := by simp [at_]
  by_cases h : r.at_ < r.len
  · let b := r.bucket_ .index
    have id_ : atI b = r.ring.bucket r.at_ := r.bucket_index .index trivial h
    have live : Plan.src.get e (atI b) = some (r.ring.at_ r.at_) := by
      rw [id_]; exact r.valid.live _ h
    have yes : Question.test e (.has Plan.src b) := by rw [Laws.has,live]; rfl
    have loan : value e (Sequence.loan Plan.src b) = Value.reference (r.ring.at_ r.at_) := by
      rw [Laws.loanValue,live]; rfl
    have idx : atI (Plan.head+Plan.ix) = r.ring.head+r.at_ := r.total .index trivial h
    have hit : Plan.lookup.answer e = ⟨true,[Plan.ring.ref,bits Plan.ix,Sequence.loan Plan.src b],[]⟩ := by
      unfold b bucket_ sum pos Plan.index_ at yes ⊢
      by_cases front : r.ring.head+r.at_ < r.ring.cap <;> simp only [front,↓reduceIte] at yes <;>
        simp [Plan.lookup,Plan.bucket,Contract.answer,Adapter.Diagram.eval,idx,←Nat.not_lt,front,h,yes,success]
    rw [Contract.spec,hit]
    simp only [Plan.lookup,interpret,List.map_cons,Option.map,root,index,loan,lookup,if_pos h]; rfl
  · have miss : Plan.lookup.answer e = ⟨false,Plan.lookup.input,[]⟩ := by
      simp [Plan.lookup,Contract.answer,Adapter.Diagram.eval,h,refuse]
    rw [Contract.spec,miss]
    simp only [Plan.lookup,interpret,List.map_cons,Option.map,root,index,lookup,if_neg h]; rfl
end Request
def lookup? := Delegate.lift Request.lookup Request.input Request.borrowed
def find? (q) := Delegate.lift (find q) (fun r=>r.val.input) (fun r=>r.val.taken q r.property)
end Ring

end Vive.Core.Reference.Library.Collection
