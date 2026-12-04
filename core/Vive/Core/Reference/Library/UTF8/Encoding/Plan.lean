-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Encoding.Pack

/-! The source constructor accepts exactly Unicode scalar values.
    The encoder returns the canonical scalar width and left-aligned
    bytes, with zero padding in the remainder of the word. -/
namespace Vive.Core.Reference.Library.UTF8.Encoding

open Collection
open Characters.Plan (Word)
namespace Plan
def n := arg "code"
def input := bits n
def token := Characters.Plan.scalar n
def cast := readOnly [input] 1 (Characters.Plan.valid_ n (yes [token]) no)
def value_ := readOnly [token] 1 (yes [input])
def choose (x : Word) (f : Width → Tree α) := Adapter.Diagram.branch (.cmp .lt x 128) (f .one)
  (.branch (.cmp .lt x 2048) (f .two) (.branch (.cmp .lt x 65536) (f .three) (f .four)))
def fill_ (w : Width) := yes [bits (assemble w n),bits (.lit w.size.toUInt64)]
def encode := readOnly [token] 2 (choose n fill_)
end Plan
theorem choose_eq (r : Input) (x : Word) (f : Width → Tree α) :
    (Plan.choose x f).eval (Question.test r) = (f (shape (index r x))).eval (Question.test r) := by
  simp only [Plan.choose,Adapter.Diagram.eval,Laws.lt,decide_eq_true_eq]
  let k := index r x
  change (if k<128 then _ else if k<2048 then _ else if k<65536 then _ else _)=(f (shape k)).eval _
  unfold shape; split <;> first | rfl | split <;> first | rfl | split <;> rfl
def code (r : Input) := index r Plan.n
def val (r : Input) := Value.word (code r).toUInt64
def box (r : Input) := Value.record [val r]
theorem bits (r : Input) : Collection.value r Plan.input=val r := by simp [Plan.input,val,code,index]
theorem raw_ (r : Input) : Collection.value r Plan.token=box r := by
  unfold Plan.token Characters.Plan.scalar
  rw [Iterator.tuple_value]
  change Value.record [Collection.value r Plan.input]=_; rw [bits]; rfl
theorem cast (r : Input) : Plan.cast.spec r=
    Laws.observed r [Plan.input] 1 (if unicode (code r) then some [box r] else none) := by
  unfold Plan.cast
  rw [Laws.read,Characters.legal]
  unfold code; split <;> simp [yes,no,Adapter.Diagram.eval,raw_]
theorem value_ (r : Input) : Plan.value_.spec r=Laws.observed r [Plan.token] 1 (some [val r]) := by
  unfold Plan.value_; rw [Laws.read]; simp [yes,Adapter.Diagram.eval,bits]
def outputs (c : Nat) := [Value.word (wire c),Value.word (len c).toUInt64]
theorem encoded (r : Input) (v : unicode (code r)) :
    Plan.encode.spec r = Laws.observed r [Plan.token] 2 (some (outputs (code r))) := by
  unfold Plan.encode; rw [Laws.read,choose_eq]
  have e := emitted (r:=r) (x:=Plan.n) v
  simp [Plan.fill_,yes,Adapter.Diagram.eval,outputs,code,len,e]; rfl

end Vive.Core.Reference.Library.UTF8.Encoding
