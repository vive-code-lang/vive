-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Partition.Shape
import Vive.Compiler.Correspondence.Tasks.Partition.Physical

namespace Vive.Compiler.Correspondence.Tasks.Partition
open Core Reference

/-- Both windows read their bounds and parent descriptors from the
    original caller. Their saved descriptors are retained in reverse
    order for the caller's restoration. -/
theorem prepare_two (wa : readByteView s args[l.position]! = .ok x)
    (a : readArg s l.start = .ok lo) (b : readArg s l.count = .ok width)
    (u : x.window lo.toNat width.toNat = some first)
    (wb : readByteView s args[r.position]! = .ok y)
    (c : readArg s r.start = .ok start) (d : readArg s r.count = .ok size)
    (v : y.window start.toNat size.toNat = some second) :
    prepareCall s args [l,r] = .ok (some (
      (((args.map (fun i => s[i]!)).toArray.set! l.position (some (.byteView first))).set! r.position (some (.byteView second))),
      [(r.position,y),(l.position,x)])) := by
  change (readByteView s args[l.position]! >>= _) = _
  simp only [wa,a,b,u,bind,Except.bind]
  change (readByteView s args[r.position]! >>= _) = _
  simp only [wb,c,d,v,bind,Except.bind]
  rfl

def sent (forward : Bool) (parent : ByteView) (pivot : Nat) (rest : Slots) : Slots :=
  #[view (left forward parent pivot),view (right forward parent pivot)] ++ rest

private theorem read_extra {i : Nat} (hit : i < rest.size) : (work parent pivot rest n t)[2+i]! = rest[i] := by
  have ge : ¬ 2+i < 2 := by omega
  simp [ge,Nat.add_sub_cancel_left,work,supplied,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_append,hit]

private theorem copied : ((List.range' 2 rest.size).map (fun i => (work parent pivot rest n t)[i]!)).toArray = rest := by
  apply Array.ext
  · simp
  · intro i _ hi
    simpa using (read_extra (parent := parent) (pivot := pivot) (n := n) (t := t) hi)

private theorem forwarded : ((arguments rest.size).map (fun i => (work parent pivot rest n t)[i]!)).toArray =
    #[view parent,view parent] ++ rest := by
  unfold arguments
  rw [List.map_append,←List.append_toArray,copied]
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem replaced (rest : Slots) :
    ((#[x,x] ++ rest).set! 0 l).set! 1 r = #[l,r] ++ rest := by
  simp [Array.set!_eq_setIfInBounds]

private theorem pair {a b c d : Arg}
    (ha : readArg (work parent pivot rest n t) a = .ok lo) (hb : readArg (work parent pivot rest n t) b = .ok width)
    (u : parent.window lo.toNat width.toNat = some l)
    (hc : readArg (work parent pivot rest n t) c = .ok pos) (hd : readArg (work parent pivot rest n t) d = .ok len)
    (v : parent.window pos.toNat len.toNat = some r) :
    prepareCall (work parent pivot rest n t) (arguments rest.size) [⟨0,a,b⟩,⟨1,c,d⟩] =
      .ok (some (#[view l,view r] ++ rest,[(1,parent),(0,parent)])) := by
  have run := prepare_two (args := arguments rest.size) (l := ⟨0,a,b⟩) (r := ⟨1,c,d⟩)
    (by simp [arguments]) ha hb u (by simp [arguments]) hc hd v
  rw [forwarded,replaced] at run
  exact run

/-- On an admitted pivot both views reach the dispatcher in order,
    all remaining arguments are forwarded, and both saved views
    refer to the full original parent. -/
theorem prepared {parent : ByteView} (size : parent.length < UInt64.size) (valid : pivot ≤ parent.length) :
    prepareCall (splitAt parent pivot.toUInt64 rest) (arguments rest.size) (windows forward rest.size) =
      .ok (some (sent forward parent pivot rest,[(1,parent),(0,parent)])) := by
  have width := (Library.word_sub valid)
  have pivotBound : pivot < UInt64.size := by omega
  have tailBound : parent.length - pivot < UInt64.size := by omega
  have start : parent.window (0:UInt64).toNat pivot.toUInt64.toNat = some (lower parent pivot) := by
    simpa [UInt64.toNat_ofNat_of_lt' pivotBound] using cut_lower valid
  have end_ : parent.window pivot.toUInt64.toNat (parent.length.toUInt64 - pivot.toUInt64).toNat =
      some (upper parent pivot) := by
    simpa only [width,UInt64.toNat_ofNat_of_lt' pivotBound,UInt64.toNat_ofNat_of_lt' tailBound] using cut_upper valid
  cases forward
  · exact pair rfl read_pivot start read_pivot read_tail end_
  · exact pair read_pivot read_tail end_ rfl read_pivot start

end Vive.Compiler.Correspondence.Tasks.Partition
