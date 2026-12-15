-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Measure

/-! Resolve a resident loan or a subrange against the original
    allocation. A failed read returns the untouched frame. -/
namespace Vive.Core.Reference.Library.Collection

variable {c : Contract} {b : Branch c}

def borrowable (k : Form) (shared : Bool) := k=.sparse || k.erased=.buffer || (k.erased=.slice && !shared)
def viewable (k : Form) (shared : Bool) := k=.compact || k.erased=.buffer || (k.erased=.slice && !shared)
def borrowed (slots : Slots) (m : Memory) (dst : Nat) : Option Value → Result Reference.Effect
  | some v => .ok ⟨true,slots.set! dst (some (.reference v)),m⟩
  | _ => .ok ⟨false,slots,m⟩

theorem borrow {d : Store k} (h : borrowable k share) (e : liveAt slots src = .ok (held share (Store.raw d)))
    (idx : readArg slots a = .ok w) :
    runOp policy slots m (.borrowCell dst src a)=borrowed slots m dst (Store.get d w.toNat) := by
  cases k <;> cases share <;> try contradiction
  all_goals simp only [runOp,idx,e,held,Store.raw,Store.slice,Store.get,Store.range,Store.denseGet,Store.unpack,
    Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure]
  all_goals rfl

private def projectRange (v : Subarray Value) (i n : Nat) (slots : Slots) (m : Memory) (dst : Nat) : Result Reference.Effect :=
  match Span.project v i n with
  | some w => .ok ⟨true,slots.set! dst (some (Store.slice w)),m⟩
  | _ => .ok ⟨false,slots,m⟩
private theorem view {d : Store k} (h : viewable k share) (e : liveAt slots src = .ok (held share (Store.raw d)))
    (idx : readArg slots a = .ok i) (len : readArg slots z = .ok n) :
    runOp policy slots m (.openSlice dst src a z)=projectRange (Store.range d) i.toNat n.toNat slots m dst := by
  cases k <;> cases share <;> try contradiction
  all_goals simp only [runOp,projectWindow,Value.elements,Value.liveCells?,idx,len,e,held,
    Store.raw,Store.slice,Store.range,Store.unpack,projectRange,
    Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure]
  all_goals split <;> simp_all only []

private theorem complete {d : Store k} (h : viewable k share)
    (e : liveAt slots src = .ok (held share (Store.raw d))) :
    runOp policy slots m (.object (.reborrow dst src)) =
      .ok ⟨true,slots.set! dst (some (Store.slice (Store.range d))),m⟩ := by
  simp only [runOp,objectOp,e,bind,Except.bind,pure,Except.pure]
  cases k <;> cases share <;> try contradiction
  all_goals simp [held,Store.raw,Store.slice,Store.range,Value.whole,Value.liveCells?,
    Array.toSubarray, Compaction.pending_size, Compaction.pending_toArray]

private theorem opened {d : Store k} :
    projectRange (Store.range d) i n slots m dst = .ok ⟨Store.inside d i n,
      if Store.inside d i n then slots.set! dst (some (Store.part d i n)) else slots,m⟩ := by
  by_cases ok : i+n≤(Store.range d).size <;> simp [Store.inside,projectRange,Span.project,ok,Store.slice,Store.part]

theorem wordValue (x : Given b) (h : f.number? a=some n) :
    readArg ((world b x).slots f) a = .ok (evaluate x.val (Adapter.Formula.get n)) := by
  rw [←number x n]
  exact (world b x).arg h

private def access (f : Frame) (dst : Nat) (t : Term) (ok : Bool) := if ok then f.set! dst t.symbol else f
private theorem get (x : Given b) (l : Located f src) (h : borrowable l.source.kind l.shared)
    (arg : readArg ((world b x).slots f) a = .ok (evaluate x.val i))
    (ok : Question.test x.val (.has l.source i)=found) :
    runOp policy ((world b x).slots f) m (.borrowCell dst src a) =
      .ok ⟨found,(world b x).slots (access f dst (element l.source i).ref found),m⟩ := by
  rw [borrow h (l.live x) arg]
  change borrowed _ _ _ (l.source.get x.val (index x.val i)) = _
  change (l.source.get x.val (index x.val i)).isSome=found at ok
  rw [←ok]
  have slot : (world b x).value (element l.source i).ref.symbol =
      some (.reference ((l.source.get x.val (index x.val i)).getD default)) := rfl
  cases e : l.source.get x.val (index x.val i)
  · rfl
  · simp only [borrowed,Option.isSome,access,↓reduceIte,Adapter.Env.put,slot,e]; rfl

private theorem within (x : Given b) (l : Located f src) (h : viewable l.source.kind l.shared)
    (arg : readArg ((world b x).slots f) a = .ok (evaluate x.val i))
    (size : readArg ((world b x).slots f) z = .ok (evaluate x.val n))
    (ok : Question.test x.val (.range l.source i n)=found) :
    runOp policy ((world b x).slots f) m (.openSlice dst src a z) =
      .ok ⟨found,(world b x).slots (access f dst (part l.source i n) found),m⟩ := by
  change Store.inside (x.val.store l.source) (evaluate x.val i).toNat (evaluate x.val n).toNat=found at ok
  rw [view h (l.live x) arg size,opened,ok]
  cases found
  · rfl
  · simp only [↓reduceIte,access,Adapter.Env.put]; rfl

def access? (b : Branch c) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .borrowCell dst src a => do
    let l ← locate? f src
    if h : borrowable l.source.kind l.shared then
      let ⟨i,e⟩ ← Adapter.Reader.number f a
      let val := Adapter.Formula.get i
      let ⟨ok,known⟩ ← ask b (.has l.source val)
      return ⟨ok,access f dst (element l.source val).ref ok,m,fun x => get x l h (wordValue x e) (known x)⟩
    none
  | .object (.reborrow dst src) => do
    let l ← locate? f src
    if h : viewable l.source.kind l.shared then
      return ⟨true,access f dst (.atom (.whole l.source)) true,m,fun x => by
        dsimp only
        simp only [access,↓reduceIte,Adapter.Env.put]
        exact complete h (l.live x)⟩
    none
  | .openSlice dst src a z => do
    let l ← locate? f src
    if h : viewable l.source.kind l.shared then
      let ⟨i,e⟩ ← Adapter.Reader.number f a
      let ⟨n,v⟩ ← Adapter.Reader.number f z
      let val := Adapter.Formula.get i
      let count := Adapter.Formula.get n
      let ⟨ok,known⟩ ← ask b (.range l.source val count)
      return ⟨ok,access f dst (part l.source val count) ok,m,fun x => within x l h (wordValue x e) (wordValue x v) (known x)⟩
    none
  | _ => none

end Vive.Core.Reference.Library.Collection
