-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Element.Model
import Vive.Core.CopyBytes.Access

/-! A complete prefix is published only after validation. The
    model writes in byte order regardless of the field sizes in Core. -/
namespace Vive.Core.Reference.Library.PackedKey.Export
open Adapter

structure Input where
  k : Key
  sized : k.sized
  dst : ByteView
  fits : Bytes.sized dst
  writable : dst.external
  offset : UInt64
  policy : RunPolicy
  mem : Memory
  backed : Bytes.Backed mem dst

structure Request extends Input where
  count : UInt64

private theorem join (data : ByteArray) (f g : Nat → UInt8)
    (same : ∀ i<n,g i=f (j+i)) :
    CopyBytes.writeBytes (CopyBytes.writeBytes data start f j) (start+j) g n =
    CopyBytes.writeBytes data start f (j+n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [CopyBytes.writeBytes,ih (fun i lt=>same i (by omega)),same n (by omega),Nat.add_assoc]
    rfl

namespace Request
variable (x : Request)
def n := x.count.toNat
def groups := x.n/8
def tail := x.n%8
def room := x.offset.toNat+x.n≤x.dst.length
def valid := x.n≤x.k.size.toNat ∧ x.room
instance : Decidable x.room := inferInstanceAs (Decidable (_≤_))
instance : Decidable x.valid := inferInstanceAs (Decidable (_≤_ ∧ x.room))
def target : ByteView :=
  {x.dst with start:=if x.n=0 then x.dst.start else x.dst.start+x.offset.toNat,length:=x.n}
def after (n : Nat) : Memory :=
  let data := CopyBytes.writeBytes x.mem.regions[x.dst.region]! x.target.start x.k.octet n
  {x.mem with regions:=x.dst.region.set x.mem.regions data}
def result := if x.valid then x.after x.n else x.mem
def args := #[some (ContentKey.view x.k),Bytes.view x.dst,word x.offset,word x.count]
def spec : Call := ⟨x.args,x.mem,x.policy,x.groups,decide x.valid,x.args,x.result⟩

theorem opened : x.dst.window x.offset.toNat x.n=if x.room then some x.target else none := by
  by_cases h : x.offset.toNat+x.n≤x.dst.length
  · simp [ByteView.window,room,target,h,Nat.not_lt_of_ge h]
  · simp [ByteView.window,room,h,Nat.lt_of_not_ge h]
theorem zero : x.after 0=x.mem := by simp [after,CopyBytes.writeBytes]
theorem packet (ok : x.valid) (lt : 8*i<x.n) : i<x.k.data.cells.size := by
  have:=ok.1;rw [x.sized];unfold extent;omega

theorem written (layout : ByteLayout) (v : UInt64)
    (same : ∀ j<layout.bytes,(v >>> (layout.shiftAt j).toUInt64).toUInt8=x.k.octet (i+j)) :
    RepeatedStores.writeField x.target (x.after i) i v layout=x.after (i+layout.bytes) := by
  let f := fun j => (v >>> (layout.shiftAt j).toUInt64).toUInt8
  have eq := join x.mem.regions[x.dst.region]! x.k.octet f (start:=x.target.start) same
  simp only [RepeatedStores.writeField,ByteRegion.modify,after,show x.target.region=x.dst.region from rfl]
  rw [ByteRegion.set_update _ _ (fun d=>CopyBytes.writeBytes d _ _ _),eq]

private theorem backed_ (ok : x.room) (lt : 0<x.n) : Interleaving.valid x.mem x.target := by
  have le : x.offset.toNat+x.n≤x.dst.length := ok
  obtain ⟨reg,range,held⟩ := x.backed.nonempty (show 0<x.dst.length by omega)
  refine ⟨reg,?_,held⟩
  change (if x.n=0 then x.dst.start else x.dst.start+x.offset.toNat)+x.n≤x.mem.regions[x.dst.region]!.size
  rw [if_neg (by omega)];omega

private def content (k i : Nat) := if i<k then x.k.octet i else Bytes.byte x.mem x.target i
private theorem edited (ok : x.room) (le : j≤x.n) : Bytes.Edited x.target x.mem (x.after j) (x.content j) := by
  induction j with
  | zero=>rw [zero];exact Bytes.Edited.same _ _
  | succ j ih=>
    have h := (ih (by omega)).write (x.backed_ ok (by omega)) (show j<x.target.length from le) (x.k.octet j) x.writable
    have byte_ : Bytes.write (x.after j) x.target j (x.k.octet j)=x.after (j+1) := by
      apply x.written .u8
      intro i lt
      change i<1 at lt
      rw [show i=0 by omega];simp [ByteLayout.shiftAt,ByteLayout.bigEndian]
    rw [byte_] at h
    refine h.agrees ?_
    intro i _
    unfold content
    by_cases eq : i=j
    · simp [eq]
    · simp [eq,show (i<j+1)=(i<j) by apply propext;omega]

theorem published (ok : x.valid) : Bytes.Edited x.target x.mem x.result x.k.octet := by
  rw [result,if_pos ok]
  exact (x.edited ok.2 (Nat.le_refl _)).agrees fun _ lt=>if_pos lt
end Request

def Input.full (x : Input) : Request := ⟨x,x.k.size⟩
def Input.args (x : Input) := #[some (ContentKey.view x.k),Bytes.view x.dst,word x.offset]
def Input.spec (x : Input) := {x.full.spec with args:=x.args,out:=x.args}
end Vive.Core.Reference.Library.PackedKey.Export
