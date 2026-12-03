-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Bounds
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Decimal

/-! The companion must fit one endpoint per payload row plus
    the initial zero. Its largest stored value is the decoded
    payload length. These conditions characterize admission. -/
namespace ViveProofs.CoreSyntax.Physical.Tables.Offsets
open Vive.Compiler.Correspondence.Iteration (endpoints)
open Vive.Core.TableSpec (maxCount)
open Vive.Core (WordWidth)
open Vive.Frontend (locatedLine)

def FitsIndex (wd : WordWidth) (xs : List (List UInt64)) :=
  xs.length + 1 ≤ maxCount ∧ xs.flatten.length < 2^wd.bits

def encoded (xs : List (List UInt64)) := (endpoints 0 xs).map Nat.toUInt64

theorem contents_iff {data : Array UInt64} (h : Decoding w d.body.toList xs) (room : xs.flatten.length ≤ maxCount) :
    Contents ⟨wd,data⟩ ((rows d xs).map (locatedLine path)) ↔ FitsIndex wd xs ∧ data.toList = encoded xs := by
  have orig : ((rows d xs).map (locatedLine path)).map Vive.Core.Line.words =
      (endpoints 0 xs).map (fun n => [toString n]) := by
    rw [List.map_map]; exact rendered h
  have wide : ∀ n ∈ endpoints 0 xs, n < 2^64 := (all_iff xs).mpr (Nat.lt_of_le_of_lt room (by decide))
  have count (eq : data.toList = encoded xs) : data.size = xs.length + 1 := by
    simpa [encoded,length] using congrArg List.length eq
  unfold Contents
  rw [decimal _ wide orig,all_iff]
  constructor
  · rintro ⟨⟨fits,e⟩,_,size⟩
    exact ⟨⟨(count e) ▸ size,fits⟩,e⟩
  · rintro ⟨⟨size,fits⟩,e⟩
    refine ⟨⟨fits,e⟩,?_⟩
    change 0 < data.size ∧ data.size ≤ maxCount
    rw [count e]
    exact ⟨Nat.succ_pos _,size⟩

end ViveProofs.CoreSyntax.Physical.Tables.Offsets
