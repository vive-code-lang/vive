-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Prefix.State

/-! The physical temporary can be narrower than the carrier.
    Both its unsigned computation and the assignment conversion
    preserve every bit observed by the final byte mask. -/
namespace ViveProofs.Renderer.Views.Prefix
open Vive C.Views C.Views.Prefix
open Paint (slot)
open C.Views.Lanes (word number)
open Workers (WordVal word_cast)
variable {w : Worker} {p : Plan} {a : Shape w p} {s : Slots} {d : Descriptor} {hi i z : UInt64}

theorem truncate (v : UInt64) : byte v = v.toUInt8.toUInt64 := by
  rw [UInt64.toUInt64_toUInt8]
  apply UInt64.toNat_inj.mp
  rw [byte,UInt64.toNat_and,UInt64.toNat_mod]
  exact Nat.and_two_pow_sub_one_eq_mod v.toNat 8

theorem supported (ok : p.mode) : Core.LowWord.modular p.update := by
  unfold Plan.mode at ok
  cases neg : p.negate <;> cases op : p.vector.op <;> simp_all [Plan.update,Core.LowWord.modular]

abbrev part (p : Plan) (z : UInt64) (x : UInt8) := (p.update.eval z x.toUInt64).toUInt32.toUInt64
abbrev sampled (a : Shape w p) (s : Slots) (x : UInt8) := slot s a.fields.sample x.toUInt64
abbrev combined (a : Shape w p) (s : Slots) (z : UInt64) (x : UInt8) := slot (sampled a s x) a.fields.work (part p z x)
abbrev reset (p : Plan) (i : UInt64) := i == 0 && p.start != .carry
abbrev kept (a : Shape w p) (s : Slots) (i z : UInt64) (x : UInt8) :=
  slot (if reset p i then sampled a s x else combined a s z x) a.fields.state (update p (i==0) z x.toUInt64)

variable (h : At a s d hi i z) (x : UInt8)
include h

theorem At.accept : At a (kept a s i z x) d hi i (update p (i==0) z x.toUInt64) := by
  unfold kept
  split
  · exact (h.read _).put _
  · exact ((h.read _).tmp _).put _

private theorem At.fetched : readWord (sampled a s x) a.fields.sample = some x.toUInt64 := by
  simp [sampled,slot,readWord,h.temp]

theorem At.first :
    (Block.assign p.state (.cast .u64 (word a.src)) l).eval w.vars (sampled a s x) m =
      some (.running ⟨l,slot (sampled a s x) a.fields.state x.toUInt64,m⟩) := by
  have v := eval_cast (numberCell a.pos.2.2.2.1 (h.fetched x)) .u64
  rw [word_cast] at v
  have carry := (h.read x.toUInt64).carry
  simp [Block.eval,integer v,Paint.storeSlot a.pos.2.2.1 (Paint.bound carry)]

theorem At.combine :
    (Block.assign a.tmp (p.value a.src) l).eval w.vars (sampled a s x) m = some (.running ⟨l,combined a s z x,m⟩) := by
  have ar := Words.LowBits.modular (Words.LowBits.cast (h.read x.toUInt64).seed)
    (Words.LowBits.cast (numberCell a.pos.2.2.2.1 (h.fetched x))) (supported a.net.2.2.2)
  have eq : value (lookup w.vars (sampled a s x)) (p.value a.src) = some (part p z x) := by
    rw [value,ar]
    simp only [Option.map,toWord,Words.LowBits.number,part,← UInt32.toNat_toUInt64,word_cast,Int.toNat_ofNat,UInt64.ofNat_toNat]
  have pos := a.pos.2.2.2.2.1
  have place : putWord w.vars (sampled a s x) a.tmp (part p z x) = some (combined a s z x) := by
    simp [putWord,pos,guard,convert,combined,sampled,slot,h.work,part,-UInt64.toUInt64_toUInt32]
  simp [Block.eval,eq,place,-UInt64.toUInt64_toUInt32]

theorem At.mask :
    (Block.assign p.state (C.Views.Prefix.masked a.tmp) l).eval w.vars (combined a s z x) m =
      some (.running ⟨l,slot (combined a s z x) a.fields.state (byte (p.update.eval z x.toUInt64)),m⟩) := by
  have hit : readWord (combined a s z x) a.fields.work = some (part p z x) := by
    simp [combined,sampled,slot,readWord,h.work]
  have v := Words.LowBits.mask (numberCell a.pos.2.2.2.2.1 hit)
    (eval_literal (word_range 255)) (.inr (by decide))
  have dropped : byte (part p z x) = byte (p.update.eval z x.toUInt64) := by
    simp only [truncate,part,UInt32.toUInt8_toUInt64,UInt64.toUInt8_toUInt32]
  have eq : value (lookup w.vars (combined a s z x)) (C.Views.Prefix.masked a.tmp) = some (byte (p.update.eval z x.toUInt64)) := by
    rw [value,v]
    simp only [Option.map,toWord,word_cast,← dropped,Int.toNat_ofNat,UInt64.ofNat_toNat,byte]
  have carry := ((h.read x.toUInt64).tmp (part p z x)).carry
  simp [Block.eval,eq,Paint.storeSlot a.pos.2.2.1 (Paint.bound carry),-UInt64.toUInt64_toUInt32]

end ViveProofs.Renderer.Views.Prefix
