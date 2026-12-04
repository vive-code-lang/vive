-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF16.Reader
import Vive.Core.Reference.Library.UTF8.Characters.History

/-! A bounded sequence of successful emissions is an exact prefix
    of the UTF-16 encoding. The remaining cursor denotes the
    suffix, including a pending low surrogate at a partial pair. -/
namespace Vive.Core.Reference.Library.UTF16

namespace Cursor
def emitted (s : Cursor) : Nat → List Nat
  | 0 => []
  | n+1 => s.item.toList ++ emitted s.step n
def after (s : Cursor) : Nat → Cursor
  | 0 => s
  | n+1 => after s.step n
theorem prefix_ (s : Cursor) (n) : s.emitted n=s.sequence.take n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [emitted,ih,s.complete.1,s.complete.2]; cases s.sequence <;> simp
theorem suffix (s : Cursor) (n) : (s.after n).sequence=s.sequence.drop n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [after,ih,s.complete.2]; cases s.sequence <;> simp
theorem initial_ (s : UTF8.Characters.Cursor) : (start s).sequence=units s.letters := rfl
def source (s : Cursor) := UTF8.Views.range s.env s.chars.lo s.chars.hi
def packet_ (s : Cursor) (before : Value) : Adapter.Call :=
  let arg := some s.chars.owner
  ⟨#[arg,some before,none],s.chars.text.mem,s.chars.text.policy,0,true,#[arg,some before,some s.token],s.chars.text.mem⟩
def opening (s : UTF8.Characters.Cursor) := (start s).packet_ (UTF8.Views.token s.lo s.hi)
def clone (s : Cursor) := s.packet_ s.token
theorem opened (s : UTF8.Characters.Cursor) : UTF8.Views.Plan.encode16.spec (start s).source=opening s := rfl
theorem cloned (s : Cursor) : UTF8.Views.Plan.clone16.spec s.source=s.clone := rfl
end Cursor

end Vive.Core.Reference.Library.UTF16
