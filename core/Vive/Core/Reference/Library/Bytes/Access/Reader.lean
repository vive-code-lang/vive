-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Access.Model
import Vive.Core.Reference.Library.Adapter.Cases

/-! Supply the byte effects to the existing symbolic procedure reader.
    The client chooses the operand that denotes the byte position and
    can extend the labels for its own scalar calculations. -/
namespace Vive.Core.Reference.Library.Bytes.Access
open Adapter

inductive Label (W : Type) where
  | extent | index | prior | value | local_ (tag : W)
  deriving DecidableEq, Repr

abbrev Slot (W : Type) := Symbol (Label W) Unit
abbrev Frame (W : Type) := Template (Label W) Unit
def object : Slot W := .object ()
def lit (n : UInt64) : Slot W := .word (.lit n)
def reg (tag : Label W) : Slot W := .word (.ref tag)

def Probe.env (x : Probe) (extra : W → UInt64) : Env (Label W) Unit where
  scalar
    | .extent => x.view.length.toUInt64
    | .index => x.index
    | .prior => x.prior
    | .value => x.value
    | .local_ tag => extra tag
  object _ := .byteView x.view
  policy := x.policy
  memory m := if m = 0 then x.mem else x.after

private theorem Probe.held (x : Probe) {s : Frame W} (src : s[i]? = some object) :
    readByteView ((x.env extra).slots s) i = .ok x.view := by
  have value : liveAt ((x.env extra).slots s) i = .ok (.byteView x.view) := (x.env extra).live src rfl
  simp [readByteView,value,bind,Except.bind,pure,Except.pure]

variable {I W : Type} (probe : I → Probe) (extra : I → W → UInt64)

abbrev world : World I (Label W) Unit := fun x => (probe x).env (extra x)

structure Focus where
  position : Number (Label W)
  read : Bool
  store : Bool
  atIndex : ∀ x, (world probe extra x).number position = (probe x).index
  readable : ∀ x, (probe x).readable = read
  storable : ∀ x, (probe x).storable = store

variable {probe extra}

def Focus.effect [DecidableEq W] (focus : Focus probe extra) (op : Op) (s : Frame W) (m : Nat) :
    Option (Adapter.Effect (world probe extra) op s m) :=
  match op,m with
  | .len dst i,m =>
    if src : s[i]? = some object then some ⟨true,s.set! dst (reg .extent),m,fun x => by
      have value : liveAt ((world probe extra x).slots s) i = .ok (.byteView (probe x).view) :=
        (world probe extra x).live src rfl
      dsimp only
      simp only [runOp,readLength,value,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
    else none
  | .byteLoad dst i key .u8,0 =>
    if h : s[i]? = some object ∧ s.number? key = some focus.position then
      some ⟨focus.read,if focus.read then s.set! dst (reg .prior) else s,0,fun x => by
        have at_ := (world probe extra x).arg h.2
        rw [focus.atIndex] at at_
        change runOp (probe x).policy _ (probe x).mem _ = _
        rw [(probe x).load ((probe x).held h.1) at_,focus.readable]
        cases focus.read <;> simp only [Bool.false_eq_true,↓reduceIte,Env.put] <;> rfl⟩
    else none
  | .byteStore i key value .u8,0 =>
    if h : s[i]? = some object ∧ s.number? key = some focus.position ∧ s.number? value = some (.ref .value) then
      some ⟨focus.store,s,if focus.store then 1 else 0,fun x => by
        have at_ := (world probe extra x).arg h.2.1
        rw [focus.atIndex] at at_
        change runOp (probe x).policy _ (probe x).mem _ = _
        rw [(probe x).store ((probe x).held h.1) at_ ((world probe extra x).arg h.2.2),focus.storable]
        cases focus.store <;> rfl⟩
    else none
  | _,_ => none

end Vive.Core.Reference.Library.Bytes.Access
