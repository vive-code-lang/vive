-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive

/-! The byte windows handed to a synchronous line callback.
    The cursor advances over ordinary bytes, emits the
    pending range at LF, and emits an unterminated last
    range at the last byte. A trailing LF ends the scan. -/
namespace Vive.Core.Reference.Library.VisitLines

abbrev Bytes := List UInt8
abbrev lf : UInt8 := 10

structure Window where
  first : Nat
  count : Nat
  terminated : Bool
  deriving Repr, DecidableEq

def Window.width (w : Window) := w.count + if w.terminated then 1 else 0
def Window.view (parent : ByteView) (w : Window) := ByteView.mk parent.region (parent.start+w.first) w.count

def scan (start cursor : Nat) : Bytes → List Window
  | [] => []
  | byte :: tail =>
    if byte = lf then ⟨start,cursor-start,true⟩ :: scan (cursor+1) (cursor+1) tail
    else if tail.isEmpty then [⟨start,cursor-start+1,false⟩]
    else scan start (cursor+1) tail

def windows := scan 0 0

/-- A lossless partition into LF-free segments and their delimiters. -/
inductive Partition : Nat → Bytes → List Window → Prop where
  | empty : Partition i [] []
  | final (ne : bytes ≠ []) (plain : lf ∉ bytes) : Partition i bytes [⟨i,bytes.length,false⟩]
  | next (plain : lf ∉ a) (rest : Partition (i+a.length+1) b xs) :
      Partition i (a ++ lf :: b) (⟨i,a.length,true⟩ :: xs)

private theorem scanning (rest : Bytes) (plain : lf ∉ pre) (closed : rest = [] → pre = []) :
    Partition i (pre ++ rest) (scan i (i+pre.length) rest) := by
  induction rest generalizing i pre with
  | nil => rw [closed rfl]; exact .empty
  | cons a tail ih =>
    rw [scan]
    by_cases br : a = lf
    · subst a
      simp only [if_true,Nat.add_sub_cancel_left]
      exact .next plain (ih (pre := []) (by simp) (fun _ => rfl))
    have next : lf ∉ pre ++ [a] := by simp [plain,Ne.symm br]
    rw [if_neg br]
    by_cases end_ : tail = []
    · subst tail
      simp only [List.isEmpty_nil,↓reduceIte,Nat.add_sub_cancel_left]
      simpa using (Partition.final (i := i) (bytes := pre ++ [a]) (by simp) next)
    have advance := ih (i := i) next (fun impossible => (end_ impossible).elim)
    simpa [end_,List.isEmpty_iff,Nat.add_assoc] using advance

theorem split (bytes : Bytes) : Partition 0 bytes (windows bytes) := scanning bytes (pre := []) (by simp) (fun _ => rfl)

theorem Partition.total (p : Partition start bytes parts) : (parts.map Window.width).sum = bytes.length := by
  induction p with
  | empty => rfl
  | final => simp [Window.width]
  | next _ _ ih => simp [Window.width,ih]; omega

theorem Partition.no_calls (p : Partition start bytes parts) : parts = [] ↔ bytes = [] := by
  cases p with
  | empty => simp
  | final ne _ => simp [ne]
  | next => simp

theorem Partition.short (p : Partition start bytes parts) : parts.length ≤ bytes.length := by
  induction p with
  | empty => simp
  | final ne _ => simpa only [List.length_cons,List.length_nil] using (show 0 < _ from List.length_pos_iff.mpr ne)
  | next _ _ ih => simp; omega

end Vive.Core.Reference.Library.VisitLines
