-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Lowered

/-! For an initialized slice of octets, the logical check and selected byte read agree with the corresponding access to its supplied backing bytes. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference Vive.Core.BitDemand.Flow
open Renderer.ByteAccess (payload)
open Renderer.ByteIO (fetch)
open Vive.C.ByteIO (assemble)
variable {cells : Array Value} {l : ByteLayout} {i : Nat}

def Backed (cells : Array Value) (first : Nat) (v : ByteView) (mem : Memory) (i : Nat) (l : ByteLayout) :=
  ∀ j < l.bytes, cells[first+i+j]? = some (.octet (fetch v mem i j))

private def collect (l : ByteLayout) (get : Nat → UInt8) (word : UInt64) (lane : Nat) :=
  word ||| ((get lane).toUInt64 <<< (l.shiftAt lane).toUInt64)

private def addLane (l : ByteLayout) (cells : Array Value) (start lane : Nat) (word : UInt64) : Result (ForInStep UInt64) :=
  match cells[start+lane]? with
  | some (.octet byte) => .ok (.yield (word ||| (byte.toUInt64 <<< (l.shiftAt lane).toUInt64)))
  | _ => .error "reference: expected an initialized octet"

private theorem loop {get : Nat → UInt8} (xs : List Nat) (init : UInt64)
    (same : ∀ j ∈ xs, cells[start+j]? = some (.octet (get j))) :
    forIn xs init (addLane l cells start) = .ok (xs.foldl (collect l get) init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons j tail ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp same
    rw [List.forIn_cons,addLane,here]
    exact ih _ rest

private theorem shaped (valid : Backed cells first v data i l) :
    forIn ([:l.bytes] : Std.Range) 0 (addLane l cells (first+i)) = .ok (v.wordAt data i l) := by
  rw [Std.Range.forIn_eq_forIn_range']
  simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  rw [←List.range_eq_range',loop _ _ (fun j hj => valid j (List.mem_range.mp hj))]
  have assembled : assemble (Vive.C.ByteIO.lanes l) (fetch v data i) = v.wordAt data i l :=
    Renderer.ByteIO.assembled l v data i
  rw [←assembled,assemble,Vive.C.ByteIO.lanes,List.foldl_map]
  rfl

private theorem readSlice (src_ : liveAt s src = .ok (.slice cells first stop)) (arg : readArg s idx = .ok x)
    (ok : x.toNat+l.bytes ≤ stop-first) (valid : Backed cells first v data x.toNat l) :
    runOp policy s m (.octetLoad dst src idx l) = .ok ⟨true,s.set! dst (some (.word (v.wordAt data x.toNat l))),m⟩ := by
  simp only [runOp,src_,arg,bind,Except.bind,Nat.not_lt.mpr ok,↓reduceIte,pure,Except.pure]
  change (forIn ([:l.bytes] : Std.Range) 0 (addLane l cells (first+x.toNat)) >>= _) = _
  rw [shaped valid]
  rfl

theorem slice (choice : fits l mask (pick l)) (src_ : liveAt s src = .ok (.slice cells first stop))
    (arg : readArg s idx = .ok x) (valid : x.toNat + l.bytes ≤ stop-first → Backed cells first v data x.toNat l) :
    operation pick policy s m (.octetLoad dst src idx l) = if x.toNat + l.bytes ≤ stop-first then
      .ok ⟨true,s.set! dst (some (.word (payload v data x.toNat (pick l)))),m⟩ else .ok ⟨false,s,m⟩ := by
  have eq := physical (window choice) v data x.toNat
  by_cases ok : x.toNat + l.bytes ≤ stop-first
  · rw [if_pos ok,operation,readSlice src_ arg ok (valid ok)]
    simp only [Except.map,publish,loadSite,adjust_set,eq,↓reduceIte]
  · simp [operation,runOp,src_,arg,ok,Nat.lt_of_not_ge ok,bind,Except.bind,pure,Except.pure,Except.map,publish]

end ViveProofs.Optimization.BitDemand
