-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Load
import Vive.Core.Reference.Library.Collection.Region.Reader

/-! Subranges preserve the original backing. Byte windows use the
    parent start for a zero-width result; word spans use the
    requested offset even at the end of the source. -/
namespace Vive.Core.Reference.Library.Collection

namespace Project
open Adapter (Formula)
variable {c : Contract} {b : Branch c}
private def out (v : Object) (f : Frame) (j : Nat) (ok : Bool) := if ok then f.set! j (.object (.atom v)) else f

private theorem span (x : Given b) (l : Located f i) (k : Load.wordStore l)
    (arg : readArg ((world b x).slots f) a=.ok (evaluate x.val p))
    (size : readArg ((world b x).slots f) z=.ok (evaluate x.val n))
    (known : Question.test x.val (.fits l.source p n)=ok) :
    runOp policy ((world b x).slots f) m (.openSpan j i a z) =
      .ok ⟨ok,(world b x).slots (out (.wordPart l.source p n) f j ok),m⟩ := by
  obtain ⟨h,eq⟩ := Load.words x l k
  let part := Span.project (Store.words (x.val.store l.source)) (index x.val p) (index x.val n)
  have applies : part.isSome=ok := by
    rw [←known,Question.test,←eq]
    by_cases yes : index x.val p + index x.val n ≤ (x.val.store l.source).words.size
    · simp [part,Span.project,yes,Nat.not_lt.mpr yes]
    · simp [part,Span.project,yes,Nat.lt_of_not_ge yes]
  have val : (world b x).value (.object (.atom (.wordPart l.source p n))) =
      some (.span (part.getD #[].toSubarray)) := rfl
  simp only [runOp,projectWindow,h,arg,size,bind,Except.bind,pure,Except.pure]
  rw [←applies]
  have same : Span.project (Store.words (x.val.store l.source)) (evaluate x.val p).toNat (evaluate x.val n).toNat=part := rfl
  rw [same]
  cases e : part
  · rfl
  · simp only [Option.isSome,out,↓reduceIte,Adapter.Env.put,val,e]; rfl



def effect? (b : Branch c) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .openSpan j i a z => do
    let l ← locate? f i
    if h : Load.wordStore l then
      let ⟨off,o⟩ ← Adapter.Reader.number f a
      let ⟨size,e⟩ ← Adapter.Reader.number f z
      let p := Formula.get off
      let n := Formula.get size
      let ⟨ok,t⟩ ← ask b (.fits l.source p n)
      return ⟨ok,out (.wordPart l.source p n) f j ok,m,fun x => span x l h (wordValue x o) (wordValue x e) (t x)⟩
    none
  | .openWindow addr => Region.effect? b addr f m
  | _ => none
end Project

end Vive.Core.Reference.Library.Collection
