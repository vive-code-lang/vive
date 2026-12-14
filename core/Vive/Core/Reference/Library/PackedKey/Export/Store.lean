-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Load
import Vive.Core.Reference.Library.PackedKey.Export.Plan
import Vive.Core.Reference.Library.PackedKey.Export.Window

namespace Vive.Core.Reference.Library.PackedKey.Export
open Adapter

private def at_ (s : Phase) := if s=.full then i else groups
private theorem addr (r : Given s) (nz : 0<width s) : eval r.val (at_ s)=r.val.i.toUInt64 := by
  cases s with
  | enter=>contradiction
  | full=>rfl
  | tail t=>change eval _ groups=_;rw [count,(last r).2.1]

def load (s : Phase) (f : Template F Part) (m j d : Nat) arg :
    Option (Adapter.Effect (world s) (.load j d arg) f m) :=
  if h : 0<width s ∧ f.object? d=some (.ref (.atom .owner)) ∧ f.number? arg=some (.ref (at_ s)) then
    some ⟨true,f.set! j (num packet),m,fun r=>by
      obtain ⟨ok,hi⟩ := enough r h.1
      have size := r.val.x.packet ok (show 8*r.val.i<r.val.x.n by have:=h.1;omega)
      exact loadPacket (world s r) _ h.2.1 rfl h.2.2 (addr r h.1) size rfl⟩
  else none

private theorem write (r : Given s) (f : Template F Part) (l : ByteLayout)
    (dst : f.object? v=some (.atom .target))
    (pos : f.number? arg=some (.ref (position s m)))
    (payload : f.number? val=some (.ref (encode m l)))
    (limit : m+l.bytes≤width s) (be : l.bigEndian=true ∨ l=.u8) :
    let e := world s r
    runOp e.policy (e.slots f) (e.memory m) (.byteStore v arg val l) =
      .ok ⟨true,e.slots f,e.memory (m+l.bytes)⟩ := by
  let c := r.val
  let x := c.x
  let e := world s r
  let p := 8*c.i+m
  let wire := eval c (cursor m)
  have size : 0<l.bytes := by cases l <;>decide
  have positive : 0<width s := by omega
  have le : width s≤8 := by cases s <;>simp [width]
  have inside : p+l.bytes≤x.n := by have:=(enough r positive).2;change 8*r.val.i+m+l.bytes≤r.val.x.n;omega
  have small : p<2^64 := by have:=x.count.toNat_lt;unfold Request.n at inside;omega
  have asNat : p.toUInt64.toNat=p := UInt64.toNat_ofNat_of_lt' small
  have view : readByteView (e.slots f) v=.ok x.target := by unfold readByteView;rw [e.held dst];rfl
  have idx : readArg (e.slots f) arg=.ok p.toUInt64 := by
    rw [←index r m positive];exact e.arg pos
  have data : readArg (e.slots f) val=.ok (field wire l) := by
    rw [←result c m l];exact e.arg payload
  have room : p.toUInt64.toNat+l.bytes≤x.target.length := by rw [asNat];exact inside
  have emitted := x.emit l be wire (p:=p) (fun j lt=>byte c (show m+j<8 by omega))
  change runOp _ _ (x.after p) _=.ok ⟨_,_,x.after (8*c.i+(m+l.bytes))⟩
  rw [RepeatedStores.run_store_field view idx data room (unsigned wire l) x.writable,asNat,emitted,←Nat.add_assoc]

def store (s : Phase) (f : Template F Part) (m j : Nat) arg val l :
    Option (Adapter.Effect (world s) (.byteStore j arg val l) f m) :=
  if h : f.object? j=some (.atom .target) ∧ f.number? arg=some (.ref (position s m)) ∧
      f.number? val=some (.ref (encode m l)) ∧ m+l.bytes≤width s ∧ (l.bigEndian=true ∨ l=.u8) then
    some ⟨true,f,m+l.bytes,fun r=>write r f l h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  else none
end Vive.Core.Reference.Library.PackedKey.Export
