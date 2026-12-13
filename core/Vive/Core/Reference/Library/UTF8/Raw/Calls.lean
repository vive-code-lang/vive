-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Raw.Scheme
import Vive.Core.Reference.Library.UTF8.Window.Reader
import Vive.Core.Reference.Library.Bytes.Scan.Reader

/-! The prefix reader loads the next packed word. Its window
    result agrees exactly with the bounded scalar scan at the
    cursor, including the error code carried back to the caller. -/
namespace Vive.Core.Reference.Library.UTF8.Raw

open Adapter
private def scanIn : Frame := #[source,.vacant]
private def scanOut : Frame := #[source,reg .count]
private def prefix_ (b : Bool) : Frame :=
  #[source,reg .pos,reg .room,if b then reg .bits else .vacant]
private def checkIn : Frame := #[reg .bits,reg .room,.vacant,.vacant]
private def checkOut (b : Bool) : Frame := #[reg .bits,reg .room,reg .used,status b]
private def packet (x : Cursor) : Window.Packet := ⟨x.packet,x.room.toUInt64,x.r.mem,x.r.policy⟩
private theorem agree (x : Cursor) : (packet x).result = x.consume := by
  change chunk _ x.room.toUInt64.toNat = _
  rw [UInt64.toNat_ofNat_of_lt' x.room_fit]; rfl

private def scan_ (c : Implementation (Bytes.Scan.spec .ascii) p q) :
    Summary (env (k := .enter (.scan b))) p (entry env q scanIn) 0 :=
  ⟨true,scanOut,0,c.cost,false,fun x => c.executes x.cur.r,by intro n; contradiction⟩

private def load (c : Prefix.Worker p q) :
    Summary (env (k := .visit b)) p (entry env q (prefix_ false)) 0 :=
  ⟨true,prefix_ true,0,⟨c.cost.fixed,0⟩,false,fun x => c.executes x.live,by intro n; contradiction⟩

private theorem render (x : Input (.visit b)) :
    Window.output (packet x.cur) x.cur.consume = (env x).slots (checkOut b) := by
  have e : validated x.cur.consume=b := x.known.2
  conv => rhs; arg 2; rw [←e]
  simp only [Window.output,packet,err,checkOut,status,validated,Env.slots,List.map_toArray,List.map_cons,List.map_nil,
    Env.value,reg,Env.number,env]
  cases x.cur.consume.error <;> rfl

private def check_ (c : Window.Worker p q) :
    Summary (env (k := .visit b)) p (entry env q checkIn) 0 :=
  ⟨b,checkOut b,0,⟨c.cost.fixed,0⟩,false,fun x => by
    let y := packet x.cur
    have h : Returns p y.policy c.cost.fixed (Machine.frame q (Window.args y)) y.mem
      (validated y.result) (Window.output y y.result) y.mem := c.executes y
    rw [agree,render,x.known.2] at h
    exact h,by intro n; contradiction⟩

def worker (p : Checked) : (k : Phase) → Summarize (env (k:=k)) p
  | .enter (.scan _) => fun q f m => do
    if h : f=scanIn ∧ m=0 then
      let c ← Bytes.Scan.raw? .ascii p q
      return h.1 ▸ h.2 ▸ scan_ c
    none
  | .visit _ => fun q f m => do
    if h : f=prefix_ false ∧ m=0 then
      let c ← Prefix.raw? p q
      return h.1 ▸ h.2 ▸ load c
    if h : f=checkIn ∧ m=0 then
      let c ← Window.raw? p q
      return h.1 ▸ h.2 ▸ check_ c
    none
  | _ => fun _ _ _ => none

end Vive.Core.Reference.Library.UTF8.Raw
