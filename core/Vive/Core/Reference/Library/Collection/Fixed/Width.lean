-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Fixed.Model

/-! The width witness has a binary constructor for each next bit.
    It rejects a leading zero or an overflowing left shift. -/
namespace Vive.Core.Reference.Library.Collection

namespace Fixed

namespace Reader
open Dense (Buffer)
def cells : Collection.Source := ⟨.buffer,"cells"⟩
def width := arg "width"
def rows := arg "rows"
def idx := arg "index"
def mark (n : Scalar) := tuple [bits n]
def shape := mark width
def data := store cells
def array := tuple [data]
def table := tuple [data,shape,bits rows]
def storage (v : Buffer) : (t : Form) → Store t
  | .buffer => (v.cap,v.items)
  | t => Store.blank t
def assign (r : Fixed.Input α) (v : Buffer) (w n i : UInt64) : Collection.Input where
  store := fun t => storage v t.kind
  scalar name := if name=="width" then w else if name=="rows" then n else i
  mem := r.mem
  policy := r.policy
def basic (r : Fixed.Input α) (w : UInt64) := assign r ⟨0,#[]⟩ w 0 0
def sized (r : Fixed.Input UInt64) := basic r r.data
def constant (one : Bool) := readOnly [] 1 (yes [mark (.lit (Width.bit one).toUInt64)])
def start? (one : Bool) := Delegate.lift (c:=constant one) (Width.start one) (fun r => basic r 0) (fun _ => rfl)
def read := readOnly [shape.ref] 1 (yes [bits width])
def read? := Delegate.lift (c:=read) Width.read sized (fun _ => rfl)
def add (odd : Bool) := (width <<< (1:Scalar)) + (.lit (Width.bit odd).toUInt64 : Scalar)
def limit := Question.cmp .le width 9223372036854775807
def nonzero := Question.cmp .lt 0 width
def next (odd : Bool) := readOnly [shape.ref] 1
  (.branch nonzero (.branch limit (yes [mark (add odd)]) no) no)
variable (r : Fixed.Input UInt64)
private theorem actual (odd) : evaluate (sized r) (add odd) = (2*r.data.toNat+Width.bit odd).toUInt64 := by
  change (r.data <<< 1) + (Width.bit odd).toUInt64 = _
  rw [show (2*r.data.toNat+Width.bit odd).toUInt64=(2*r.data.toNat).toUInt64+(Width.bit odd).toUInt64 by
    exact UInt64.ofNat_add ..]
  congr 1

private theorem lower : nonzero.test (sized r)=decide (0<r.data.toNat) := rfl
private theorem upper : limit.test (sized r)=decide (r.data.toNat<2^63) := by
  apply Bool.eq_iff_iff.mpr
  change decide (r.data.toNat ≤ 9223372036854775807)=true ↔ _
  simp only [decide_eq_true_eq]; omega
theorem step (odd) : (next odd).spec (sized r)=Width.build odd r := by
  simp only [next,Contract.spec,Contract.answer,readOnly,Adapter.Diagram.eval_bind,Adapter.Diagram.eval,
    lower,upper,decide_eq_true_eq,Collection.yes,Collection.no,Width.build,Width.next,Width.allowed]
  by_cases lo : 0<r.data.toNat <;> by_cases hi : r.data.toNat<2^63 <;>
    simp only [lo,hi,↓reduceIte,true_and,false_and,Adapter.Diagram.eval]
  · rw [←actual]; rfl
  all_goals rfl
def build? (odd) := Delegate.lift (c:=next odd) (Width.build odd) sized (step · odd)
end Reader
end Fixed

end Vive.Core.Reference.Library.Collection
