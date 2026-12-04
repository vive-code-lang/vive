-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteIO.Model
import Vive.Core.Reference.Library.Collection.Delegate
import Vive.Core.Reference.Library.Collection.Laws.Model

/-! Instantiate the symbolic worker reader with a typed byte view
    and the mathematical payload of each public field. -/
namespace Vive.Core.Reference.Library.ByteIO

namespace Reader
open Collection
def source : Source := ⟨.bytes,"view"⟩
def pos := arg "offset"
def order := arg "order"
def raw := arg "word"
def storage (v : ByteView) : (f : Form) → Store f | .bytes => v | k => Store.blank k
def input (r : Probe) (x := (0:UInt64)) : Input where
  store := fun s => storage r.view s.kind
  scalar n := if n=="offset" then r.offset else if n=="order" then r.order else x
  mem := r.mem
  policy := r.policy
def choose (f : Format) (g : ByteLayout → Tree Outcome) :=
  let a := g (layout f.width true)
  if f.dynamic then .branch (.cmp .eq order 0) a (g (layout f.width false)) else a
theorem chosen (r : Probe) (x : UInt64) (f : Format) (g) :
    (choose f g).eval (Question.test (input r x)) = (g (r.layout f)).eval (Question.test (input r x)) := by
  rcases f with ⟨w,_|_⟩
  · rfl
  change (if r.order == 0 then _ else _) = (g (layout w (r.order == 0))).eval _
  cases r.order == 0 <;> rfl

def sign (w : Width) (t : Scalar) := if w = .i16 then .bin (.ashr .u16) t 0 else t
def packed (w : Width) (t : Scalar) := if w = .i16 then .bin .band (sign w t) 65535 else t
theorem signed (w) (v : Scalar) : evaluate r (sign w v)=visible w (evaluate r v) := by cases w <;> rfl
theorem packed_eq (w) (v : Scalar) : evaluate r (packed w v)=wire w (evaluate r v) := by cases w <;> rfl

def fields (f : Format) (out : Option Scalar) : Fields :=
  let base := if f.dynamic then [store source,bits pos,bits order] else [store source,bits pos]
  fill base ++ [out.map bits]
theorem rendered (r : Probe) (x : UInt64) (f : Format) (out) :
    interpret (input r x) (fields f out) = r.frame f (out.map (evaluate (input r x))) := by
  rcases f with ⟨w,_|_⟩ <;> cases out
  · rfl
  · rename_i n
    cases n <;> rfl
  · rfl
  · rename_i n
    cases n <;> rfl

def loaded (f : Format) (l : ByteLayout) := sign f.width (compute (.byte source l) pos 0)
def load (f : Format) : Contract :=
  ⟨fields f none,choose f fun l => .branch (.fits source pos (Load.width l))
    (success (fields f (some (loaded f l)))) (refuse (fields f none))⟩
private theorem payload (f : Format) (r : Probe) :
    evaluate (input r) (loaded f (r.layout f))=visible f.width (r.payload f) := by
  rw [loaded,signed]; rfl
private theorem fits (f : Format) (r : Probe) :
    Question.test (input r) (.fits source pos (Load.width (r.layout f)))=decide (r.fits f) := by
  rw [Question.test,Load.width_exact]; rfl
theorem reads (f : Format) (r : Probe) : (load f).spec (input r)=reading f r := by
  unfold load
  simp only [Contract.spec,Contract.answer,chosen,Adapter.Diagram.eval,fits,success,refuse]
  by_cases h : r.fits f <;>
    simp only [reading,Probe.read,h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,rendered,
      Option.map,payload] <;> rfl
def read? (f : Format) := Delegate.lift (c:=load f) (reading f) (fun r => input r) (reads f)
end Reader

end Vive.Core.Reference.Library.ByteIO
