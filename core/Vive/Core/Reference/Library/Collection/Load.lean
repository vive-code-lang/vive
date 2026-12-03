-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Window

/-! Fetch an unsigned word or a packed field of bytes. Bounds are
    relative to the source view, with a complete-width check before
    the packed read. -/
namespace Vive.Core.Reference.Library.Collection

namespace Load
open Adapter (Formula)
variable {c : Contract} {b : Branch c}
def wordStore (l : Located f i) := l.source.kind=.owner || (l.source.kind=.span && !l.shared)
def byteStore (l : Located f i) := l.source.kind=.bytes && !l.shared

theorem words (x : Given b) (l : Located f i) (k : wordStore l) :
    let data := Store.words (x.val.store l.source)
    readWords ((world b x).slots f) i=.ok data ∧ data.size=l.source.len x.val := by
  dsimp only; rw [readWords,l.live]
  rcases l with ⟨⟨kind,name⟩,sh,_⟩
  cases kind <;> cases sh <;> try contradiction
  all_goals refine ⟨rfl,?_⟩
  all_goals first | rfl | simp [Store.words,Source.len,Store.len,Array.toSubarray,Subarray.size]

theorem bytes (x : Given b) (l : Located f i) (k : byteStore l) :
    let view := Store.bytes (x.val.store l.source)
    readByteView ((world b x).slots f) i=.ok view ∧ view.length=l.source.len x.val := by
  dsimp only; rw [readByteView,l.live]
  rcases l with ⟨⟨kind,name⟩,sh,_⟩
  cases kind <;> cases sh <;> try contradiction
  exact ⟨rfl,rfl⟩

def out (op : Operator) (i : Scalar) (f : Frame) (j : Nat) (ok : Bool) :=
  if ok then f.set! j (.word (.ref (compute op i 0))) else f
def width (l : ByteLayout) : Scalar := .lit l.bytes.toUInt64
theorem width_exact (r : Input) (l : ByteLayout) : index r (width l)=l.bytes := by cases l <;> rfl

private theorem load (x : Given b) (l : Located f i) (k : wordStore l)
    (arg : readArg ((world b x).slots f) a=.ok (evaluate x.val p))
    (known : Question.test x.val (.fits l.source p 1)=ok) :
    runOp policy ((world b x).slots f) m (.load j i a) = .ok ⟨ok,(world b x).slots (out (.word l.source) p f j ok),m⟩ := by
  let data := Store.words (x.val.store l.source)
  obtain ⟨h,h'⟩ := words x l k
  change decide ((evaluate x.val p).toNat < l.source.len x.val)=ok at known
  rw [←h'] at known
  have got : (world b x).value (.word (.ref (compute (.word l.source) p 0))) =
        some (.word ((data[(evaluate x.val p).toNat]?).getD 0)) := rfl
  cases ok
  · have miss : (Store.words (x.val.store l.source))[(evaluate x.val p).toNat]?=none := getElem?_neg _ _ (of_decide_eq_false known)
    simp only [runOp,h,arg,miss,bind,Except.bind,pure,Except.pure]; rfl
  · have yes := getElem?_pos (Store.words (x.val.store l.source)) (evaluate x.val p).toNat (of_decide_eq_true known)
    unfold data at got
    simp only [runOp,h,arg,out,↓reduceIte,Adapter.Env.put,got,yes,bind,Except.bind,pure,Except.pure]; rfl

private theorem packed (x : Given b) (l : Located f i) (k : byteStore l)
    (arg : readArg ((world b x).slots f) a=.ok (evaluate x.val p))
    (known : Question.test x.val (.fits l.source p (width layout))=ok) :
    runOp policy ((world b x).slots f) x.val.mem (.byteLoad j i a layout) =
      .ok ⟨ok,(world b x).slots (out (.byte l.source layout) p f j ok),x.val.mem⟩ := by
  obtain ⟨h,h'⟩ := bytes x l k
  simp only [Question.test,width_exact,←h'] at known
  unfold index at known
  simp only [runOp,h,arg,bind,Except.bind,pure,Except.pure]
  cases ok
  · rw [if_pos (Nat.lt_of_not_ge (of_decide_eq_false known))]; rfl
  · rw [if_neg (Nat.not_lt.mpr (of_decide_eq_true known))]
    simp only [out,↓reduceIte,Adapter.Env.put]; rfl

def effect? (b : Branch c) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op,m with
  | .load j i a,m => do
    let l ← locate? f i
    if h : wordStore l then
      let ⟨pos,w⟩ ← Adapter.Reader.number f a
      let p := Formula.get pos
      let ⟨ok,t⟩ ← ask b (.fits l.source p 1)
      return ⟨ok,out (.word l.source) p f j ok,m,fun x => load x l h (wordValue x w) (t x)⟩
    none
  | .byteLoad j i a layout,0 => do
    let l ← locate? f i
    if h : byteStore l then
      let ⟨pos,w⟩ ← Adapter.Reader.number f a
      let p := Formula.get pos
      let ⟨ok,t⟩ ← ask b (.fits l.source p (width layout))
      return ⟨ok,out (.byte l.source layout) p f j ok,0,fun x => packed x l h (wordValue x w) (t x)⟩
    none
  | _,_ => none
end Load

end Vive.Core.Reference.Library.Collection
