-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Views.Ranges

/-! The source retains ownership through mutable string windows.
    Iterators borrow the same bounds while their transient state
    records any pending surrogate or cached separator. -/
namespace Vive.Core.Reference.Library.UTF8

namespace Views

open Collection
namespace Plan
def mutable (a b : Collection.Scalar) := tuple [string,bits a,bits b]
def loan (a b : Collection.Scalar) := some (mutable a b)
def acquire : Contract := ⟨[string,none],Collection.success [none,loan 0 (length_ .string)]⟩
def release : Contract := ⟨[loan left right,none],Collection.success [none,string]⟩
def fitting := Adapter.Diagram.branch (.cmp .le low high)
  (boundary .string low (boundary .string high (yes []) no) no) no
def limited : Contract :=
  let args := [some string,some (bits low),some (bits high),none]
  ⟨args,fitting.bind fun hit => if hit.isSome then Collection.success [none,bits low,bits high,loan low high] else refuse args⟩
def pair := iter view
def chars := iter (tuple [bits left,bits left,bits right])
def utf16 (q : Collection.Scalar) := tuple [bits left,bits right,bits q]
def encode16 := iter (utf16 0)
def clone16 := let u := utf16 (arg "pending"); readOnly [holder .string,u] 1 (yes [u])
def words :=
  let cache := token 18446744073709551615 0
  iter (tuple [bits left,bits right,cache,cache])
def back := arg "reverse"
def policy := arg "kind"
def remove (segment : Bool) : Contract :=
  let a := absolute low
  let b := absolute high
  let input := fun w x => fill ([holder .string,w,bits low,bits high,bits back]++if segment then [bits policy] else [])++[x]
  let init := input view none
  let keep := fun w result => Collection.success (input w (some result))
  let head_ := token left a
  let tail_ := token b right
  let matched := token a b
  let front := if segment then
    Adapter.Diagram.branch (.cmp .eq policy 2) (keep tail_ (token left b)) (keep tail_ head_)
    else keep tail_ matched
  let rear := keep head_ (if segment then tail_ else matched)
  ⟨init,(sub .string).result.bind fun ok =>
    if ok.ok then .branch (.cmp .eq back 0) front rear else refuse init⟩
end Plan

open Adapter (Diagram)
def validRange (r : Input) := index r Plan.low≤index r Plan.high ∧ edge .string r (index r Plan.low) ∧ edge .string r (index r Plan.high)
instance (r) : Decidable (validRange r) := inferInstanceAs (Decidable (_ ∧ _))
private theorem fits (h : bounded .string r) :
    (eval r Plan.fitting).isSome=decide (validRange r) := by
  have right := source_eval (i:=Plan.high) (by decide) h
  have left := source_eval (i:=Plan.low) (by decide) h
  unfold eval at right left
  unfold eval Plan.fitting
  simp only [Diagram.eval,Laws.le,decide_eq_true_eq]
  by_cases le : index r Plan.low≤index r Plan.high
  · rw [if_pos le,left]
    by_cases a : edge .string r (index r Plan.low)
    · rw [if_pos a,right]; split <;> simp_all [validRange,yes,no,Diagram.eval]
    · simp [validRange,a,no,Diagram.eval]
  · simp [validRange,le,no,Diagram.eval]
theorem acquired (h : bounded .string r) : (Plan.limited.spec r).ok ↔ validRange r := by
  have e := fits h
  unfold eval at e
  simp only [Contract.spec,Contract.answer,Plan.limited,Diagram.eval_bind,e]
  split <;> simp_all [Diagram.eval,Collection.success,refuse]
theorem transferred (h : bounded .string r) (v : valid .string r) (ok : (Plan.limited.spec r).ok) :
    Clean (next (bytes .string r) (index r Plan.low)) (index r Plan.high-index r Plan.low) := by
  obtain ⟨ordered,a,b⟩ := (acquired h).mp ok; exact v.part a b ordered
end Views

end Vive.Core.Reference.Library.UTF8
