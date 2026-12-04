-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePlane.Model
import Vive.Core.Reference.Library.ByteIO.Reader

/-! Constructing a plane validates the complete physical extent
    with one probe. A zero-row plane needs no such probe. -/
namespace Vive.Core.Reference.Library.BytePlane

namespace Reader
open Collection
abbrev src := ByteIO.Reader.source
def data := store src
def start := arg "origin"
def pitch := arg "pitch"
def width := arg "width"
def readable (padded : Bool) := if padded then arg "readable" else width
def rows := arg "rows"
def idx := arg "index"
def grid (padded : Bool) (i : Scalar) := Region.row (.source src) start (readable padded) pitch rows i
def shape (padded : Bool) := tuple [bits start,bits pitch,bits width,bits (readable padded),bits rows]
def assign (r : BytePlane.Source) (index := (0:UInt64)) : Input where
  scalar n := match n with
    | "origin" => r.shape.origin
    | "pitch" => r.shape.pitch
    | "width" => r.shape.width
    | "readable" => r.shape.readable
    | "rows" => r.shape.rows
    | _ => index
  store := fun s => ByteIO.Reader.storage r.view s.kind
  mem := r.mem
  policy := r.policy
def args (padded : Bool) (out : Option Term) :=
  let tail := if padded then [bits (readable true),bits rows] else [bits rows]
  fill ([data,bits start,bits pitch,bits width] ++ tail) ++ [out]
def narrow (padded : Bool) := Question.cmp .le width (readable padded)
def empty := Question.cmp .eq rows 0
def padding (padded : Bool) (pass no : Tree Outcome) :=
  if padded then .branch (narrow padded) pass no else pass
def initial (padded : Bool) : Contract :=
  let yes := success (args padded (some (shape padded)))
  let no := refuse (args padded none)
  ⟨args padded none,padding padded (.branch empty yes (.branch (grid padded 0).question yes no)) no⟩
variable (padded : Bool) (r : BytePlane.Source)
private theorem checked :
    let s := r.shape.padding padded
    Question.test (assign r) (narrow padded)=decide (s.width≤s.readable) := by cases padded <;> rfl
private theorem validated (pass no : Tree Outcome) :
    let s := r.shape.padding padded
    (padding padded pass no).eval (Question.test (assign r)) =
      if s.width ≤ s.readable then pass.eval (Question.test (assign r)) else no.eval (Question.test (assign r)) := by
  cases padded
  · simp [padding,Shape.padding]
  · simp [padding,Adapter.Diagram.eval,checked]
private theorem zero :
    Question.test (assign r) empty = ((r.shape.padding padded).rows == 0) := by cases padded <;> rfl
private theorem probe :
    Question.test (assign r) (grid padded 0).question = ((r.shape.padding padded).physical r.view 0).isSome := by
  cases padded <;> rfl
private theorem ready :
    let s := r.shape.padding padded
    (initial padded).answer (assign r) = if s.valid r.view then
      ⟨true,args padded (some (shape padded)),[]⟩ else ⟨false,args padded none,[]⟩ := by
  let s := r.shape.padding padded
  have ok_ : s.valid r.view ↔ s.width≤s.readable ∧ (s.rows=0 ∨ (s.physical r.view 0).isSome) := by
    rw [s.initial r.sized]
  simp only [initial,Contract.answer,success,refuse,validated,Adapter.Diagram.eval,zero padded r,probe,beq_iff_eq,decide_eq_true_eq]
  unfold s at ok_
  simp only [ok_]
  by_cases small : (r.shape.padding padded).width ≤ (r.shape.padding padded).readable <;>
    by_cases nil_ : (r.shape.padding padded).rows=0 <;> simp [small,nil_]
theorem admitted : (initial padded).spec (assign r) = create padded r := by
  simp only [Contract.spec,ready,create]
  by_cases h : (r.shape.padding padded).valid r.view
  · rw [if_pos h,decide_eq_true h]; cases padded <;> rfl
  · rw [if_neg h,decide_eq_false h]; cases padded <;> rfl
def open? := Delegate.lift (c:=initial padded) (create padded) (fun r => assign r) (admitted padded)
end Reader

end Vive.Core.Reference.Library.BytePlane
