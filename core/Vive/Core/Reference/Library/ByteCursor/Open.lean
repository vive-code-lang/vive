-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCursor.Model
import Vive.Core.Reference.Library.ByteIO.Reader

/-! The opening check uses a shift only after proving that
    conversion to bit units fits the unsigned position type. -/
namespace Vive.Core.Reference.Library.ByteCursor

namespace Reader
open Collection
abbrev src := ByteIO.Reader.source
def lo := arg "first"
def hi := arg "stop"
def width := arg "width"
def a := arg "trial.first"
def z := arg "trial.stop"
def pair (i j : Scalar) := tuple [bits i,bits j]
def main := pair lo hi
def trial := pair a z
def data := store src
def assign (r : State) (n : UInt64) (t : Interval) : Collection.Input where
  scalar name :=
    if name=="first" then r.range.first else if name=="stop" then r.range.stop
    else if name=="trial.first" then t.first else if name=="trial.stop" then t.stop else n
  store := fun s => ByteIO.Reader.storage r.view s.kind
  mem := r.mem
  policy := r.policy
def state (s : State) := assign s 0 s.range
def request (r : ByteCursor.Request) := assign r.toState r.width r.range
def pending (r : ByteCursor.Trial) := assign r.toState 0 r.part

def shift (bit : Bool) : UInt64 := if bit then 3 else 0
def capacity (bit : Bool) : UInt64 := if bit then 2305843009213693951 else 18446744073709551615
def cap (bit : Bool) := Question.cmp .le (length src) (.lit (capacity bit))
def forward := Question.cmp .le lo hi
def extent (bit : Bool) := Question.cmp .le hi ((length src) <<< (.lit (shift bit) : Scalar))
def before := [some data,some (bits lo),some (bits hi),none]
def opened := fill [data,bits lo,bits hi,main]
def start (bit : Bool) : Contract :=
  let no := refuse before
  ⟨before,.branch (cap bit) (.branch forward (.branch (extent bit) (success opened) no) no) no⟩
def limit (r : State) (bit : Bool) := scale bit r.view.length < UInt64.size
instance (r : State) (bit) : Decidable (limit r bit) := by unfold limit; infer_instance
private theorem fits (r : State) (bit : Bool) : Question.test (state r) (cap bit)=decide (limit r bit) := by
  apply Bool.eq_iff_iff.mpr
  change decide (r.view.length.toUInt64 ≤ capacity bit)=true ↔ _
  simp only [decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' r.sized]
  unfold limit scale
  cases bit
  · change r.view.length ≤ 18446744073709551615 ↔ r.view.length < 18446744073709551616; omega
  · change r.view.length ≤ 2305843009213693951 ↔ r.view.length*8 < 18446744073709551616; omega
private theorem shifted (r : State) (h : limit r bit) :
    (r.view.length.toUInt64 <<< shift bit).toNat = scale bit r.view.length := by
  rw [UInt64.toNat_shiftLeft,UInt64.toNat_ofNat_of_lt' r.sized,Nat.shiftLeft_eq]
  cases bit
  · change (r.view.length*1)%UInt64.size=r.view.length
    rw [Nat.mul_one,Nat.mod_eq_of_lt r.sized]
  · exact Nat.mod_eq_of_lt h
private theorem enough (r : State) (h : limit r bit) :
    Question.test (state r) (extent bit) = decide (r.range.stop.toNat ≤ scale bit r.view.length) := by
  have e : Question.test (state r) (extent bit) = decide (r.range.stop ≤ (r.view.length.toUInt64 <<< shift bit)) := by
    cases bit <;> rfl
  rw [e]
  simp only [UInt64.le_iff_toNat_le,shifted r h]
private theorem first (r : State) : Question.test (state r) forward = decide (r.range.first.toNat≤r.range.stop.toNat) := rfl
private theorem status (r : State) (bit) :
    (start bit).answer (state r) = if r.valid bit then ⟨true,opened,[]⟩ else ⟨false,before,[]⟩ := by
  have domain : r.valid bit ↔ limit r bit ∧ r.range.first.toNat ≤ r.range.stop.toNat ∧
      r.range.stop.toNat ≤ scale bit r.view.length := Iff.rfl
  by_cases lim : limit r bit
  · by_cases ordered : r.range.first.toNat ≤ r.range.stop.toNat <;>
      by_cases room : r.range.stop.toNat ≤ scale bit r.view.length <;>
      simp [Contract.answer,start,Adapter.Diagram.eval,fits,lim,enough r lim,first,ordered,room,domain,success,refuse]
  · simp [Contract.answer,start,Adapter.Diagram.eval,fits,lim,domain,refuse]
theorem starts (r : State) (bit) : (start bit).spec (state r)=initial bit r := by
  simp only [Contract.spec,status,initial]
  by_cases ok : r.valid bit <;> simp only [ok,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;> rfl
def open? (bit : Bool) := Delegate.lift (c:=start bit) (initial bit) state (starts · bit)
end Reader

end Vive.Core.Reference.Library.ByteCursor
