-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Optimization

/-! A public reply is an ordinary refusal or the complete tuple
returned in fields or copied to the supplied result objects. The
status and the final objects determine a unique reply. -/
namespace ViveProofs.ABI.Tuple
open Vive.C.Scalar
open Vive.Core Reference
open Vive.Compiler.Optimization (observed)

abbrev Packet := List UInt64

def transport (v : UInt64) : Int := v.toNat

def Reply (style : Bool) (k : Nat) (dst : Destinations) (caller : Store) (actual : TupleResult) : Option Packet → Prop
  | none => actual = declined style k caller
  | some packet => packet.length = k ∧ Delivered style dst (packet.map transport) caller actual

theorem Reply.status (p : Reply style k dst caller actual packet) :
    ∃ fields store, actual = .returned packet.isSome fields store := by
  cases packet with
  | none => exact ⟨_,_,p⟩
  | some raw => cases p.2 <;> exact ⟨_,_,rfl⟩

private def readBack (dst : Destinations) (i : Nat) : TupleResult → Option Int
  | .returned true (some values) _ => values[i]?
  | .returned true none store => (store (dst i).toNat).bind (·.contents)
  | _ => none

private theorem read_back {values : List Int} (p : Delivered style dst values caller actual) (found : values[i]? = some v) :
    readBack dst i actual = some v := by
  cases p with
  | fields => exact found
  | copied _ writes =>
    have cell := writes.placed i v found
    simp only [Nat.zero_add] at cell
    simp [readBack,cell]

theorem Reply.unique (a : Reply style k dst caller actual left) (b : Reply style k dst caller actual right) : left = right := by
  obtain ⟨_,_,hl⟩ := a.status
  obtain ⟨_,_,hr⟩ := b.status
  have flag := (TupleResult.returned.inj (hl.symm.trans hr)).1
  cases left <;> cases right <;> simp at flag
  case none.none => rfl
  case some.some xs ys =>
    apply congrArg some
    apply List.ext_getElem (a.1.trans b.1.symm)
    intro i hx hy
    have l := read_back a.2 (i := i) (v := transport xs[i]) (by simp [hx])
    have r := read_back b.2 (i := i) (v := transport ys[i]) (by simp [hy])
    have := Option.some.inj (l.symm.trans r)
    apply UInt64.toNat_inj.mp
    unfold transport at this
    omega

def publishesPacket (i width : Nat) (answer : Option Packet) (slots : Slots) :=
  (∀ ws ∈ answer, ws.length = width) ∧
    ∀ j, j < width → slots[i+j]? = some (((answer.getD [])[j]?).map Value.word)

theorem transport_eq {slots : Slots} {raw : List UInt64} (len : raw.length = k)
    (cells : ∀ (i : Nat) v, raw[i]? = some v → slots[n+i]? = some (some (.word v)))
    (copy : Represents n k ((List.range (n+k)).map fun i => slots[i]!) sent) :
    raw.map transport = sent := by
  apply List.ext_getElem (by simp [len,copy.1])
  intro i hi hr
  have inside : i < raw.length := by simpa using hi
  have bounds : i < k := by simpa [len] using inside
  have original := cells i raw[i] (List.getElem?_eq_getElem inside)
  obtain ⟨room,atSlot⟩ := Array.getElem?_eq_some_iff.mp original
  obtain ⟨v,stored,read⟩ := copy.2 i bounds
  simp [bounds,List.getElem_range,getElem!_pos slots (n+i) room,atSlot] at stored
  simp [hr] at read
  simp [transport,stored,read]

theorem reply (emits : publishesPacket n k packet slots)
    (rec : Receipt style dst caller n k actual (observed (n+k) (.returned packet.isSome slots))) :
    Reply style k dst caller actual packet := by
  cases packet with
  | none => exact rec
  | some xs =>
    obtain ⟨sent,copy,done⟩ := rec
    have size := emits.1 xs rfl
    have data := transport_eq (raw := xs) size (by
      intro i v found
      have inside := (List.getElem?_eq_some_iff.mp found).1
      simpa [found] using emits.2 i (by omega)) copy
    exact ⟨size,data ▸ done⟩

/-- The fresh logical slots observed on success. A failed public call
keeps any private result of the worker private. -/
def answer (n k : Nat) (ok : Bool) (slots : Slots) : Option Packet :=
  if ok then some ((List.range k).map (fun i => word slots (n+i))) else none

def Answered (n k : Nat) (mem : Memory) (source : Result (Machine.Stop × Memory)) (packet : Option Packet) :=
  ∃ ok slots, source = .ok (.returned ok slots,mem) ∧ (ok = true → Complete n k slots) ∧
    packet = answer n k ok slots

private theorem answer_iff (sourceEq : source = .ok (.returned ok slots,mem))
    (done : ok = true → Complete n k slots) (pub_ : Reply style k dst caller result (answer n k ok slots)) :
    Reply style k dst caller result packet ↔ Answered n k mem source packet := by
  constructor
  · intro received
    exact ⟨_,_,sourceEq,done,received.unique pub_⟩
  · rintro ⟨_,_,eq,_,rfl⟩
    cases eq.symm.trans sourceEq
    exact pub_

theorem Behavior.packet_iff (h : Behavior style dst caller n k mem source actual) :
    Reply style k dst caller actual packet ↔ Answered n k mem source packet := by
  cases h with
  | running fuel =>
    constructor
    · intro p
      obtain ⟨_,_,eq⟩ := p.status
      cases eq
    · rintro ⟨_,_,h,_⟩
      rw [fuel] at h
      cases h
  | refused eq => exact answer_iff eq (by simp) rfl
  | returned eq complete sent =>
    apply answer_iff eq (fun _ => complete)
    refine ⟨by simp,?_⟩
    simpa [values,Function.comp_def,transport] using sent

end ViveProofs.ABI.Tuple
