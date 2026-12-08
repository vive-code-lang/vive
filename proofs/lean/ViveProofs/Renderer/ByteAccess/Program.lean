-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteIO.Memory
import ViveProofs.Renderer.ByteAccess.Bounds

/-! The control and transfer performed by a C byte-access block,
    with its extent and any final word shift. -/
namespace ViveProofs.Renderer.ByteAccess
open Vive.Core

open Native.ByteAccess (Index)
open BitDemand (Footprint)
open Reference

inductive Block where
  | reject
  | inlineByte (required : List Test)
  | packed (refused : List Test) (displacement shift : Nat) (element : ByteIO.Program)
  deriving Repr, DecidableEq

def Block.permits (input : Inputs) : Block → Bool
  | .reject => false
  | .inlineByte required => required.all (Test.eval input)
  | .packed refused .. => !refused.any (Test.eval input)

def Block.load (host : ByteIO.Host) (input : Inputs) (view : ByteView) (m : Memory) (code : Block) : Option UInt64 :=
  if code.permits input then
    let i := input.pos.toNat
    match code with
    | .reject => none
    | .inlineByte _ => some ((ByteIO.fetch view m i 0).toUInt64)
    | .packed _ displacement bits element =>
      some (element.read host (ByteIO.fetch view m (i+displacement)) <<< bits.toUInt64)
  else none

/-- Model a C store into an addressable region. The caller supplies
    the backing. The emitted guard checks the index and value. -/
def Block.store (host : ByteIO.Host) (input : Inputs) (view : ByteView) (m : Memory)
    (_external : view.external) (code : Block) : Option Memory :=
  if code.permits input then
    let i := input.pos.toNat
    match code with
    | .reject => none
    | .inlineByte _ => some (ByteIO.commit m view i [(0,input.value.toUInt8)])
    | .packed _ displacement _ element =>
      some (ByteIO.commit m view (i+displacement) (element.write host input.value))
  else none

/-- When a path actually transfers bytes, every address lies in its
    live descriptor and all unsigned shifts have defined counts. -/
def Block.Safe (host : ByteIO.Host) (input : Inputs) (v : ByteView) (m : Memory) (code : Block) :=
  code.permits input → match code with
    | .reject => False
    | .inlineByte _ => ByteIO.Safe (ByteIO.layout .u8) host v m input.pos.toNat
    | .packed _ displacement bits element =>
      bits < 64 ∧ ByteIO.Safe element host v m (input.pos.toNat+displacement)

def readPlan (i : Index) (f : Footprint) (octets : Bool) : Block :=
  if !octets && f.logical == .u8 then .inlineByte (need i.bounds) else
  match short f.logical i.original with
  | none => .reject
  | some test => .packed (refusal test i.bounds) f.offset f.shift (ByteIO.layout f.layout)

def writePlan (i : Index) (l : ByteLayout) (fits : Bool) : Block :=
  if l == .u8 then .inlineByte (need i.bounds ++ byte fits) else
  match short l i.original with
  | none => .reject
  | some test => .packed (refusal test i.bounds ++ size l fits) 0 0 (ByteIO.layout l)

theorem read_permits {i : Index} {f : Footprint}
    (same : addresses i.original input.pos) (ok : BoundsOK input i.bounds f.logical) :
    (readPlan i f octets).permits input = true ↔ Room input f.logical := by
  unfold readPlan
  split
  · rename_i direct
    have eq := (u8_test _).mp (Bool.and_eq_true_iff.mp direct).2
    rw [eq] at ok ⊢
    exact need_room ok
  split
  · rename_i no
    simp [Block.permits,short_none same no]
  · rename_i test got
    simpa only [Block.permits,Bool.not_eq_true'] using refuse_room ok same got

theorem write_permits {i : Index} {fits : Bool}
    (same : addresses i.original input.pos) (ok : BoundsOK input i.bounds l) (small : FitsOK input fits l) :
    (writePlan i l fits).permits input = true ↔ Room input l ∧ input.value ≤ l.maxValue := by
  unfold writePlan
  split
  · rename_i direct
    cases (u8_test _).mp direct
    rw [Block.permits,List.all_append,Bool.and_eq_true_iff,need_room ok,byte_fits small]
  split
  · rename_i no
    simp [Block.permits,short_none same no]
  · rename_i test got
    rw [Block.permits,Bool.not_eq_true',List.any_append,Bool.or_eq_false_iff,refuse_room ok same got,size_fits small]

theorem read_safe {i : Index} {f : Footprint} (len : input.length.toNat = v.length)
    (backed : CopyBytes.Backed m v) (shift : f.shift < 64)
    (same : addresses i.original input.pos) (ok : BoundsOK input i.bounds f.logical) :
    (readPlan i f octets).Safe host input v m := by
  intro take
  have room := (read_permits same ok).mp take
  rw [Room,len] at room
  by_cases direct : (!octets && f.logical == .u8)
  all_goals simp only [readPlan,direct,ite_true,ite_false]
  · apply ByteIO.safe backed
    have := (ByteIO.width f.logical).1
    change input.pos.toNat + 1 ≤ v.length
    omega
  cases no : short f.logical i.original
  · apply short_none same no
    rwa [Room,len]
  · exact ⟨shift,ByteIO.safe backed (f.fits room)⟩

theorem write_safe {i : Index} {fits : Bool} (len : input.length.toNat = v.length)
    (backed : CopyBytes.Backed m v)
    (same : addresses i.original input.pos) (ok : BoundsOK input i.bounds l) (small : FitsOK input fits l) :
    (writePlan i l fits).Safe host input v m := by
  intro take
  have room := ((write_permits same ok small).mp take).1
  rw [Room,len] at room
  by_cases direct : (l == .u8)
  all_goals simp only [writePlan,direct,ite_true,ite_false]
  · apply ByteIO.safe backed
    have := (ByteIO.width l).1
    change input.pos.toNat + 1 ≤ v.length
    omega
  cases no : short l i.original
  · apply short_none same no
    rwa [Room,len]
  · exact ⟨by decide,ByteIO.safe backed room⟩

end ViveProofs.Renderer.ByteAccess
