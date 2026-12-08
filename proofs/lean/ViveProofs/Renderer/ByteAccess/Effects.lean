-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Program

/-! The guarded native block has the reference machine’s success
    and refusal outcomes for a complete field. -/
namespace ViveProofs.Renderer.ByteAccess
open Vive.Core

open Reference
open Native.ByteAccess (Index)
open BitDemand (Footprint)

private theorem byte_word (v : ByteView) (m : Memory) (i : Nat) :
    (ByteIO.fetch v m i 0).toUInt64 = v.wordAt m i .u8 := by
  simp [ByteIO.fetch,ByteView.wordAt,ByteLayout.shiftAt,ByteLayout.bigEndian,ByteLayout.bytes,
    Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure]

def payload (v : ByteView) (m : Memory) (i : Nat) (f : Footprint) :=
  (v.wordAt m (i+f.offset) f.layout) <<< f.shift.toUInt64

@[simp] theorem full_payload (v : ByteView) (m : Memory) (i : Nat) (l : ByteLayout) :
    payload v m i (.full l) = v.wordAt m i l := by simp [payload,Footprint.full]

theorem load_plan {i : Index} {f : Footprint} (whole : f.logical = .u8 → f = .full .u8)
    (same : addresses i.original input.pos) (ok : BoundsOK input i.bounds f.logical) :
    (readPlan i f octets).load host input v m =
      if Room input f.logical then some (payload v m input.pos.toNat f) else none := by
  unfold Block.load
  simp only [read_permits same ok]
  by_cases room : Room input f.logical
  · rw [if_pos room,if_pos room]
    obtain ⟨test,hit,_⟩ := (short_iff same).mpr room
    unfold readPlan
    rw [hit]
    by_cases direct : (!octets && f.logical == .u8)
    · rw [if_pos direct,whole ((u8_test _).mp (Bool.and_eq_true_iff.mp direct).2),full_payload]
      exact congrArg some (byte_word ..)
    · rw [if_neg direct]
      simp [ByteIO.read_eq,payload]
  · rw [if_neg room,if_neg room]

theorem store_plan {i : Index} {fits : Bool}
    (same : addresses i.original input.pos) (ok : BoundsOK input i.bounds l) (small : FitsOK input fits l) (external : v.external) :
    (writePlan i l fits).store host input v m external =
      if Room input l ∧ input.value ≤ l.maxValue then
        some (RepeatedStores.writeField v m input.pos.toNat input.value l) else none := by
  unfold Block.store
  simp only [write_permits same ok small]
  by_cases ok : Room input l ∧ input.value ≤ l.maxValue
  · rw [if_pos ok,if_pos ok]
    obtain ⟨test,hit,_⟩ := (short_iff same).mpr ok.1
    unfold writePlan
    rw [hit]
    by_cases direct : (l == .u8)
    · rw [if_pos direct,(u8_test _).mp direct]
      rw [←ByteIO.field_eq]
      simp [ByteIO.updates,List.range,List.range.loop,ByteLayout.bytes,ByteLayout.shiftAt,ByteLayout.bigEndian]
    · rw [if_neg direct]
      simp [ByteIO.write_eq,ByteIO.field_eq]
  · rw [if_neg ok,if_neg ok]

def loaded (dst : Nat) (s : Slots) (m : Memory) : Option UInt64 → Effect
  | some value => ⟨true,s.set! dst (some (.word value)),m⟩
  | none => ⟨false,s,m⟩

def stored (s : Slots) (m : Memory) : Option Memory → Effect
  | some out => ⟨true,s,out⟩
  | none => ⟨false,s,m⟩

theorem run_load {i : Index} (len : input.length.toNat = v.length) (base : readByteView s src = .ok v)
    (position : readArg s i.original = .ok input.pos) (ok : BoundsOK input i.bounds l) :
    runOp policy s m (.byteLoad dst src i.original l) =
      .ok (loaded dst s m ((readPlan i (.full l) false).load host input v m)) := by
  rw [load_plan (fun h => congrArg Footprint.full h) (addresses_of_read position) ok,full_payload]
  simp only [Footprint.full]
  unfold Room
  simp only [len,FieldSlice.load_region base position,FieldSlice.pack_wordAt]
  split <;> simp [loaded]

theorem run_store {i : Index} (len : input.length.toNat = v.length) (base : readByteView s dst = .ok v)
    (position : readArg s i.original = .ok input.pos) (word : readArg s arg = .ok input.value)
    (ok : BoundsOK input i.bounds l) (small : FitsOK input fits l) (external : v.external) :
    runOp policy s m (.byteStore dst i.original arg l) =
      .ok (stored s m ((writePlan i l fits).store host input v m external)) := by
  rw [store_plan (addresses_of_read position) ok small external]
  unfold Room
  simp only [len]
  split
  · rename_i good
    exact RepeatedStores.run_store_field base position word good.1 good.2 external
  · rename_i bad
    apply FieldSlice.store_refusal base position word
    by_cases room : input.pos.toNat + l.bytes ≤ v.length
    · exact .inr (UInt64.not_le.mp (fun fits => bad ⟨room,fits⟩))
    · exact .inl (by omega)

end ViveProofs.Renderer.ByteAccess
