-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Reader
import Vive.Core.Reference.Library.UTF8.Views.Roles
import Vive.Core.Reference.Library.UTF8.Views.Nested

/-! For every sequence of ends, the returned characters from
    the front, the unread interval and the reversed characters
    from the back reconstruct the input spelling exactly. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

namespace Cursor
def final (s : Cursor) : List Bool → Cursor
  | [] => s
  | b::bs => (s.next b).final bs
def emitted (s : Cursor) (side : Bool) : List Bool → Letters
  | [] => []
  | b::bs => (if side=b then (s.item b).toList else []) ++ (s.next b).emitted side bs
@[simp] theorem final_base (s : Cursor) (ds) : (s.final ds).base=s.base := by
  induction ds generalizing s with
  | nil => rfl
  | cons b bs ih => simp [final,ih]
@[simp] theorem final_text (s : Cursor) (ds) : (s.final ds).text=s.text := by
  induction ds generalizing s with
  | nil => rfl
  | cons b bs ih => simp [final,ih]
theorem count (s : Cursor) (ds : List Bool) : (s.final ds).letters.length=s.letters.length-ds.length := by
  induction ds generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [final,ih,next_letters]
    cases b <;> simp [tail,rest,orient,Nat.sub_sub,Nat.add_comm]
theorem assemble (s : Cursor) (ds : List Bool) :
    s.emitted false ds ++ (s.final ds).letters ++ (s.emitted true ds).reverse = s.letters := by
  induction ds generalizing s with
  | nil => simp [emitted,final]
  | cons b bs ih =>
    have e := ih (s.next b)
    cases got : s.item b
    · have same := s.fixed got
      simpa [emitted,final,got,same] using e
    · rename_i a
      have original : attach b a (s.next b).letters=s.letters := by rw [next_letters]; exact (attach_eq got).symm
      rw [←e] at original
      cases b <;> simpa [attach,emitted,final,got,List.append_assoc] using original
theorem valid (s : Cursor) : Clean (UTF8.next (data s.text) s.lo) (s.hi-s.lo) := s.spelling.clean
def opened (s : Cursor) : Adapter.Call :=
  let v := some (Views.token s.lo s.hi)
  ⟨#[some s.owner,v,none],s.text.mem,s.text.policy,0,true,#[some s.owner,v,some s.token],s.text.mem⟩
theorem open_ (s : Cursor) (h : s.lo=s.base) : Views.Plan.chars.spec (Views.range s.text s.lo s.hi)=s.opened := by
  have token_ : s.token=Value.record [.word s.lo.toUInt64,.word s.lo.toUInt64,.word s.hi.toUInt64] := by
    rw [token,←h]
  unfold opened; rw [token_]; rfl
end Cursor

end Vive.Core.Reference.Library.UTF8.Characters
