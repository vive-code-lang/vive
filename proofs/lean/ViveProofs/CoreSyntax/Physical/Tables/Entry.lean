-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Scalar

/-! Each lexical token contributes a full-width scalar or the
    sequence of decoded bytes in a u8 table. The capacity test
    applies to the resulting number of words. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Vive.Core (WordWidth)
open Vive.Core.WordTable (appendEntry scalar maxWord)
open Vive.Core.TableSpec (maxCount)
open Vive.Core.ByteLiterals (decode)
open Grammar.ByteLiterals (Literal)

inductive Entry : WordWidth → String → List UInt64 → Prop
  | one (src : Scalar wd tok value) (bound : Fits wd value) : Entry wd tok [value]
  | bytes (src : Literal tok bs) : Entry .u8 tok (bs.map UInt8.toUInt64)

theorem Entry.bound (h : Entry wd token vs) (m : v ∈ vs) : Fits wd v := by
  cases h with
  | one _ ok => cases List.mem_singleton.mp m; exact ok
  | bytes _ => obtain ⟨b,_,rfl⟩ := List.mem_map.mp m; exact byte_fits b

def append (data : Array UInt64) (vs : List UInt64) := (data.toList ++ vs).toArray

@[simp] theorem append_size : (append data vs).size = data.size + vs.length := by simp [append]

private theorem gather (xs : List UInt8) (data : Array UInt64) :
    xs.foldl (fun words byte => words.push byte.toUInt64) data = append data (xs.map UInt8.toUInt64) := by
  induction xs generalizing data with
  | nil => simp [append]
  | cons x xs ih => rw [List.foldl_cons,ih]; simp [append]

private theorem u8 {wd : WordWidth} : (wd == .u8) = true ↔ wd = .u8 := by cases wd <;> decide

theorem Entry.emit {data : Array UInt64} (h : Entry w token ns) (room : data.size + ns.length ≤ maxCount) :
    appendEntry name loc w (maxWord w) data token = .ok (append data ns) := by
  cases h with
  | one src fits =>
    have ne : data.size ≠ maxCount := by simp only [List.length_singleton] at room; omega
    simp [appendEntry,src.unquoted,ne,scalar_iff.mpr src,fits_iff.mp fits,append,
      Except.mapError,bind,Except.bind,pure,Except.pure]
    apply Array.toList_inj.mp; simp
  | bytes src =>
    simp only [List.length_map] at room
    simp [appendEntry,src.quoted,u8,decode_list.mpr src,Nat.not_lt_of_ge room,
      Except.mapError,bind,Except.bind,pure,Except.pure]
    apply gather

theorem entry_iff {data : Array UInt64} (init : data.size ≤ maxCount) :
    appendEntry name loc w (maxWord w) data token = .ok out ↔
      ∃ vs, Entry w token vs ∧ data.size + vs.length ≤ maxCount ∧ out = append data vs := by
  constructor
  · intro ok
    by_cases str : Vive.Core.ByteLiterals.quoted token
    · by_cases byte : w = .u8
      · subst w
        cases e : decode token with
        | error _ => simp [appendEntry,str,u8,e,Except.mapError,bind,Except.bind,pure,Except.pure] at ok
        | ok bs =>
          by_cases room : data.size + bs.size > maxCount
          · simp [appendEntry,str,u8,e,room,Except.mapError,bind,Except.bind,pure,Except.pure] at ok
          · have h := Entry.bytes (Grammar.ByteLiterals.decode_iff.mp e)
            have avail : data.size + (bs.toList.map UInt8.toUInt64).length ≤ maxCount := by simpa using room
            exact ⟨_,h,avail,Except.ok.inj (ok.symm.trans (h.emit avail))⟩
      · simp [appendEntry,str,u8,byte,bind,Except.bind] at ok
    · by_cases full : data.size = maxCount
      · simp [appendEntry,str,full,bind,Except.bind,pure,Except.pure] at ok
      · cases e : scalar w token with
        | error _ => simp [appendEntry,str,full,e,Except.mapError,bind,Except.bind,pure,Except.pure] at ok
        | ok n =>
          by_cases large : n > maxWord w
          · simp [appendEntry,str,full,e,large,Except.mapError,bind,Except.bind,pure,Except.pure] at ok
          · have h := Entry.one (scalar_iff.mp e) (fits_iff.mpr large)
            have room : data.size + [n].length ≤ maxCount := by simp only [List.length_singleton]; omega
            exact ⟨_,h,room,Except.ok.inj (ok.symm.trans (h.emit room))⟩
  · rintro ⟨_,h,room,rfl⟩
    exact h.emit room

end ViveProofs.CoreSyntax.Physical.Tables
