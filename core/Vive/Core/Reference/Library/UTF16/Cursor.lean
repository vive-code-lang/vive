-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF16.Unit
import Vive.Core.Reference.Library.UTF16.Surrogate
import Vive.Core.Reference.Library.UTF8.Characters.Cursor

/-! The remaining UTF-16 sequence consists of any held low
    surrogate followed by the code units of the unread UTF-8
    scalars. A step yields its head and retains its tail. -/
namespace Vive.Core.Reference.Library.UTF16

open UTF8.Characters (Letter)
structure Cursor where
  chars : UTF8.Characters.Cursor
  spare : Nat
  valid : spare=0 ∨ trailing spare
  advanced : spare≠0 → 0<chars.lo
namespace Cursor
variable (s : Cursor)
def start (c : UTF8.Characters.Cursor) : Cursor := ⟨c,0,.inl rfl,fun h => (h rfl).elim⟩
def onward (a : Letter) (h : s.chars.item false=some a) : Cursor where
  chars := s.chars.next false
  spare := pending a.code
  valid := tail _
  advanced _ := by
    have len := (s.chars.chosen h).valid.size
    unfold UTF8.Characters.Cursor.lo
    rw [s.chars.moved h]; change 0<a.base+a.width; omega
def step :=
  if s.spare=0 then
    match h : s.chars.item false with
    | some a => s.onward a h
    | none => s
  else start s.chars
def item := if s.spare=0 then (s.chars.item false).map (initial ∘ Letter.code) else some s.spare
def sequence := held s.spare ++ UTF16.units s.chars.letters
def token := Value.record [.word s.chars.lo.toUInt64,.word s.chars.hi.toUInt64,.word s.spare.toUInt64]
def slots (got : Option Nat) := #[some s.chars.owner,some s.token,got.map unit]
def spec : Adapter.Call :=
  ⟨s.slots none,s.chars.text.mem,s.chars.text.policy,0,s.item.isSome,s.step.slots s.item,s.chars.text.mem⟩
theorem small : s.spare<65536 := by have := s.valid; unfold trailing at this; omega
theorem miss (z : s.spare=0) (h : s.chars.item false=none) : s.item=none ∧ s.step=s := by
  simp only [item,step,z,↓reduceIte,h,Option.map_none,true_and]
  split <;> simp_all
theorem spare_ (z : s.spare≠0) : s.item=some s.spare ∧ s.step=start s.chars := by simp [step,item,z]
theorem found (z : s.spare=0) (h : s.chars.item false=some a) :
    s.item=some (initial a.code) ∧ s.step=s.onward a h := by
  simp only [item,step,z,↓reduceIte,h,Option.map_some,Function.comp_apply,true_and]
  split
  · rename_i t e; have same := Option.some.inj (e.symm.trans h); subst t; exact ⟨rfl,rfl⟩
  · simp_all
@[simp] theorem unchanged : s.step.chars.text=s.chars.text := by
  unfold step; split
  · split <;> simp [onward]
  · rfl
theorem complete : s.item=s.sequence.head? ∧ s.step.sequence=s.sequence.tail := by
  by_cases z : s.spare=0
  · cases hit : s.chars.item false
    · have h := UTF8.Characters.exhausted hit
      rw [(s.miss z hit).1,(s.miss z hit).2]
      simp [sequence,z,held,h,UTF16.units]
    · rename_i a
      obtain ⟨val,move⟩ := s.found z hit
      have e : s.chars.letters=a::(s.chars.next false).letters := by
        rw [UTF8.Characters.Cursor.next_letters]; exact UTF8.Characters.attach_eq hit
      have all : s.sequence=initial a.code::s.step.sequence := by
        rw [move,sequence,z,show held 0=[] from rfl,List.nil_append,e]; rfl
      rw [all,val]; exact ⟨rfl,rfl⟩
  · have all : s.sequence=s.spare::s.step.sequence := by rw [(s.spare_ z).2]; simp [sequence,start,held,z]
    rw [all,(s.spare_ z).1]; exact ⟨rfl,rfl⟩
def width := s.chars.hi-s.chars.lo
def extra := if s.spare=0 then 0 else 1
def low := (s.width+2)/3+s.extra
def high := s.width+s.extra
theorem bounds : s.low≤s.sequence.length ∧ s.sequence.length≤s.high := by
  have t := extent s.chars.spelling
  change (UTF16.units s.chars.letters).length≤s.width ∧ s.width≤3*(UTF16.units s.chars.letters).length at t
  by_cases z : s.spare=0 <;> simp [low,high,sequence,held,extra,z] <;> omega
theorem size : s.high<2^64 := by
  have t := s.chars.high
  have b := s.chars.bound
  have eq := s.chars.spelling.le
  have bound : s.chars.hi<2^64 := Nat.lt_of_le_of_lt t b
  unfold high width extra
  split
  · omega
  · have h := s.advanced (by assumption); omega
end Cursor

end Vive.Core.Reference.Library.UTF16
