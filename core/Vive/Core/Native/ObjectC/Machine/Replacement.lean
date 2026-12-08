-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Operands
import Vive.Core.Native.ObjectC.Machine.Numbers

namespace Vive.Core.Native.ObjectC.Machine
open Reference Reference.ObjectCodec
open C.Objects (View Assignment)
open C.Objects.Machine (Datum Bases ctype)
open Interleaving.Objects (scale)
variable {ctx : Scope} {base : Bases} {m : Memory} {c : Cells} {slots : Slots}

theorem injective {a b : View} (h : logical a = logical b) : a = b := by
  obtain ⟨r,s,n⟩ := a
  obtain ⟨t,p,o⟩ := b
  simp only [logical,ByteView.mk.injEq,ByteRegion.stored.injEq,UInt64.toNat_inj] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

theorem Store.resident (h : Match ctx base m slots c) (rep : ctx.kind slot = .view stride)
    (seen : slots[slot]? = some (some (.byteView (logical v)))) : Live ctx.alignments base m v stride := by
  obtain ⟨_,_,held⟩ := h.has (Scope.named rep) seen
  rw [rep] at held
  generalize eq : logical v = q at held
  cases held with
  | view ok => rw [injective eq]; exact ok

theorem Store.current (h : Match ctx base m slots c) (rep : ctx.kind slot = .view stride)
    (rd : readByteView slots slot = .ok v) : ∃ d, logical d = v ∧ Live ctx.alignments base m d stride := by
  obtain ⟨_,src,read⟩ := Result.bind_ok rd
  obtain ⟨_,_,held⟩ := h.live (Scope.named rep) src
  rw [rep] at held
  cases held with
  | view ok => exact ⟨_,Except.ok.inj read,ok⟩

def Within (s : Slots) (dst src : Nat) (outWidth inWidth : Nat) (d : View) :=
  let result := s.set! dst (some (.byteView (logical d)))
  result = s ∨ ∃ (p v : ByteView), readByteView s src = .ok p ∧ result = s.set! dst (some (.byteView v)) ∧
    v.region = p.region ∧ p.start ≤ v.start ∧ v.start+v.length*outWidth ≤ p.start+p.length*inWidth

theorem Store.derived (h : Match ctx base m slots c) (bound : dst < ctx.vars.length)
    (old : ctx.kind src = .view s₁) (new : ctx.kind dst = .view s₂)
    (within : Within slots dst src s₂ s₁ child) : Live ctx.alignments base m child s₂ := by
  have fit : dst < slots.size := h.width.symm ▸ Nat.lt_of_lt_of_le bound h.fits
  rcases within with keep | ⟨p,v,src_,eq,region,_,limit⟩
  · apply h.resident new
    have same := congrArg (fun s : Slots => s[dst]?) keep.symm
    simpa [fit] using same
  · have here := congrArg (fun s : Slots => s[dst]?) eq
    have same : logical child = v := by simpa [fit] using here
    obtain ⟨before,prev,live⟩ := h.current old src_
    subst p
    subst v
    have id_ : child.region = before.region := ByteRegion.stored.inj region
    have ⟨registered,size,vacant⟩ := live.resident.valid
    apply live.derived id_
    unfold Interleaving.valid
    simp only [scale,logical,id_] at *
    exact ⟨registered,Nat.le_trans limit size,vacant⟩

theorem encoded (target : ctx.home dst = some p) (spec : ctx.scalar dst ty)
    (width : data.size = (ObjectShape.scalar ty).layout.size) (item : Stored data (.scalar ty) 0 x) :
    Holds ctx.alignments base m (ctx.kind dst) x (C.Objects.Machine.decode ctx.vars p data) := by
  unfold Scope.scalar at spec
  cases st : stage (.scalar ty) <;> simp only [st] at spec
  have read := item.decoded
  rw [read_scalar,←width] at read
  rw [C.Objects.Machine.decode,Scope.typeAt spec target,spec.1]
  exact .number (fromScalar st read) (normalized _ _)

theorem loaded (target : ctx.home dst = some p) (spec : ctx.data dst s)
    (width : data.size = s.layout.size) (item : Stored data s 0 x) :
    Holds ctx.alignments base m (ctx.kind dst) x (C.Objects.Machine.decode ctx.vars p data) := by
  cases s with
  | scalar => exact encoded target spec width item
  | array | product =>
    have none_ : C.Objects.Machine.numeric ctx.vars p = none := by simpa [target] using spec.2
    rw [C.Objects.Machine.decode,none_,spec.1]
    exact .packed width (fromStored item)

theorem Store.modified (h : Match ctx base m slots c) (active : Match owner root m other frame_)
    (same : ctx.alignments = owner.alignments) (kind : owner.kind a = .view s.layout.size)
    (raw : runOp policy other m (.object (.write a i src s)) = .ok out) :
    Match ctx base out.mem slots c := by
  obtain ⟨v,get,next⟩ := Result.bind_ok raw
  obtain ⟨j,_,done⟩ := Result.bind_ok next
  dsimp only at done
  split at done
  · cases done; exact h
  simp only [pure_bind] at done
  obtain ⟨item,_,end_⟩ := Result.bind_ok done
  cases end_
  obtain ⟨d,rfl,live⟩ := active.current kind get
  exact h.after (t := s) (v := logical d) (j := j.toNat) (x := item) (same ▸ live.protectedRegion)

end Vive.Core.Native.ObjectC.Machine
