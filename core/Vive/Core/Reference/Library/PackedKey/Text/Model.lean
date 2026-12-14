-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Put.Read
import Vive.Core.Reference.Library.UTF8.Raw.Reader

/-! A malformed key refuses without packing, probing or allocating.
    A valid key uses the byte writer, including its allocation policy. -/
namespace Vive.Core.Reference.Library.PackedKey.Text
open Adapter
abbrev Request := Put.Request
def valid (x : Request) := UTF8.validated x.r.answer
theorem clean (x : Request) : valid x ↔ UTF8.Clean x.r.data x.r.len := by
  simpa [valid,UTF8.validated] using x.r.valid
def work (x : Request) := x.r.len+x.work
def spec (x : Request) :=
  let w := {x.spec with units:=work x}
  if valid x then w else {w with ok:=false,out:=x.args,final:=x.r.mem}
def stage (x : Request) := if valid x then some x.ok else none
abbrev Input := Sample stage
theorem checks (x : Input s) : valid x.val=s.isSome := by
  have e : (if valid x.val then some x.val.ok else none)=s := x.property
  cases b:valid x.val <;>simpa [b] using congrArg Option.isSome e
theorem writes (x : Input (some b)) : x.val.ok=b := by
  have e : (if valid x.val then some x.val.ok else none)=some b := x.property
  rw [checks x] at e;exact Option.some.inj e

inductive Obj where | source | old | proposal | result
  deriving DecidableEq
abbrev Frame := Template Bool Obj
def env (s : Option Bool) (x : Input s) : Env Bool Obj where
  scalar error := (if error then x.val.r.answer.error.getD 0 else x.val.r.answer.used).toUInt64
  object
    | .source => .byteView x.val.r.view
    | .old => x.val.table.owner x.val.read
    | .proposal => x.val.proposal
    | .result => x.val.result.owner x.val.read
  policy := x.val.r.policy
  memory m := if m=0 then x.val.r.mem else x.val.memory
  units := work x.val
def bytes : Symbol Bool Obj := .object .source
def args : Frame := #[.object .old,bytes,.object .proposal]
def out (b : Bool) : Frame := if b then #[.object .result,bytes,.vacant] else args
def pattern (s : Option Bool) : Pattern Bool Obj :=
  let b := s.getD false
  ⟨args,b,out b,if s.isSome then 1 else 0⟩
theorem meaning (s) (x : Input s) : (pattern s).eval (env s x)=spec x.val := by
  unfold spec;rw [checks x]
  cases s with
  | none => rfl
  | some b =>
    simp only [Put.Request.spec,Put.Request.out,writes x]
    cases b
    · rw [Put.Request.result,writes x];rfl
    · rfl

def validate : Frame := #[bytes,.vacant,.vacant]
def verdict (b : Bool) : Frame :=
  #[bytes,.word (.ref false),if b then .vacant else .word (.ref true)]
theorem result (x : Input s) : UTF8.form x.val.r x.val.r.answer=(env s x).slots (verdict s.isSome) := by
  rw [←checks x]
  cases h:x.val.r.answer.error with
  | none =>
    have yes : valid x.val=true := by simp [valid,UTF8.validated,h]
    rw [yes,UTF8.form,UTF8.err,h];rfl
  | some n =>
    have no : valid x.val=false := by simp [valid,UTF8.validated,h]
    rw [no,UTF8.form,UTF8.err,h]
    change #[_,_,word n.toUInt64]=#[_,_,word (x.val.r.answer.error.getD 0).toUInt64]
    rw [h];rfl
end Vive.Core.Reference.Library.PackedKey.Text
