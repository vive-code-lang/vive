-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.State
import ViveProofs.Renderer.Views.Mapping.Store

/-! Forward element indices remain representable as byte offsets
    throughout the loop. Backing survives any store to the same heap. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
open Core.Reference (Memory ByteView)
open ByteCopy (Locals)
variable {j : Job} {src dst : ByteView} {p : Plan} {m : Memory} {t : Locals}

structure Window (j : Job) (src dst : ByteView) (m : Memory) : Prop where
  source : Encodes j.input src
  dest : Encodes j.output dst
  input : Backed m src
  output : Backed m dst

theorem offset (enc : Encodes d v) (fit : i ≤ v.length) : i.toUInt64.toNat = i := by
  apply UInt64.toNat_ofNat_of_lt'
  exact Nat.lt_of_le_of_lt (enc.length.symm ▸ fit) (UInt64.toNat_lt d.len)

def lo (p : Plan) (i : Nat) := i*p.guard_.iw
def hi (p : Plan) (i : Nat) := i*p.guard_.ow

structure Bounds (p : Plan) (j : Job) (src dst : ByteView) : Prop where
  read : p.source.bytes = p.guard_.iw
  written : p.target.bytes = p.guard_.ow
  count : j.count.toNat = src.length
  length : lo p (j.size p) = j.count.toNat
  capacity : hi p (j.size p) ≤ dst.length

theorem bounds (c : Check find w p) (ok : j.fits p) (span : Window j src dst m) : Bounds p j src dst := by
  obtain ⟨_,len,rem,fit⟩ := ok
  have read := c.vars.2.1
  have write := c.vars.2.2.1
  have nonzero : 0 < p.guard_.ow := write ▸ (ByteIO.width p.target).1
  refine ⟨read,write,len ▸ span.source.length,?_,?_⟩
  · exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero rem)
  · exact span.dest.length ▸ (Nat.le_div_iff_mul_le nonzero).mp fit

theorem Bounds.nextRead (b : Bounds p j src dst) : lo p (i+1) = lo p i + p.source.bytes := by
  simp [lo,Nat.add_mul,b.read]

theorem Bounds.nextWrite (b : Bounds p j src dst) : hi p (i+1) = hi p i + p.target.bytes := by
  simp [hi,Nat.add_mul,b.written]

theorem Bounds.fitsRead (b : Bounds p j src dst) (h : i < j.size p) : lo p i+p.source.bytes ≤ src.length := by
  rw [←b.nextRead,←b.count,←b.length]
  exact Nat.mul_le_mul_right _ h

theorem Bounds.fitsWrite (b : Bounds p j src dst) (h : i < j.size p) : hi p i+p.target.bytes ≤ dst.length := by
  rw [←b.nextWrite]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) b.capacity

theorem Window.stores {l : Core.ByteLayout} (span : Window j src dst m) (hit : i+l.bytes ≤ dst.length) :
    Window j src dst (Core.RepeatedStores.writeField dst m i x l) := by
  have valid := span.output.nonempty (show i < dst.length by have := (ByteIO.width l).1; omega)
  have change_ := Core.Reference.Interleaving.field (word:=x) dst valid hit
  exact ⟨span.source,span.dest,span.input.imp_right change_.valid,.inr (change_.valid valid)⟩

structure Cursor (p : Plan) (t : Locals) (i : Nat) : Prop where
  read : t.read = (lo p i).toUInt64
  written : t.written = (hi p i).toUInt64

theorem Cursor.more (cs : Cursor p t i) (b : Bounds p j src dst) (span : Window j src dst m)
    (h : i < j.size p) : t.read.toNat < j.count.toNat := by
  have first := b.fitsRead h
  have width := (ByteIO.width p.source).1
  rw [cs.read,offset span.source (by omega),b.count]
  omega

theorem Cursor.done (cs : Cursor p t (j.size p)) (b : Bounds p j src dst) :
    t.read = j.count ∧ t.written = j.written p := by
  exact ⟨by rw [cs.read,b.length]; exact UInt64.ofNat_toNat,cs.written⟩

end ViveProofs.Renderer.Views.Mapping
