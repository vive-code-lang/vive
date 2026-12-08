-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Services.Endian

/-! Sequential calls pass the entire host heap across the boundary,
    including writes into the first caller's result words. Only the
    view and field width have to identify the same input on the
    second call. The wrappers may use different publication modes. -/
namespace ViveProofs.Renderer.Views.Services.Endian
open Vive Vive.Core Reference
open Library.Endian (Format)
open C.Views (Heap)
open C.Views.Runtime (Environment Active)
open ABI (Caller Reply)
variable {fmt : Format} {a b : Caller} {m n : Memory} {heap : Heap}

structure Reuses (a : Caller) (heap : Heap) (b : Caller) (n : Memory) : Prop where
  shared : n.regions = heap
  descriptor : b.view 0 = a.view 0
  count : width b = width a

private theorem Reuses.good (h : Reuses a heap b n) (valid : good a) : good b := by
  simpa [Endian.good,h.count] using valid

private theorem Reuses.room (h : Reuses a heap b n) (enough : room a) : room b := by
  simpa [Endian.room,h.count,view,h.descriptor] using enough

/-- Read one published word using the actual public return mode. -/
def received (h : Caller) (heap : Heap) (k : Nat) : Reply → Option UInt64
  | .flag true => h.read k heap
  | .record true xs => xs[k]?
  | _ => none

theorem payload (reply : Document.Delivery w a m out (some [tag,x]) answer heap) :
    received a heap 1 answer = some x := by
  have result := reply.result
  simp only [ABI.Answer] at result
  split at result
  · obtain ⟨rfl,_⟩ := result
    rfl
  · obtain ⟨rfl,_,word_⟩ := result
    exact word_ 1 (by simp)

variable {o : Supplied.Origin} {s : Supplied.Snapshot o}
variable {env : Environment} {h : Caller}

private theorem first (c : Certificate s root req fmt op profile) :
    C.Views.Region.view 0 (op=.write) ∈ c.wrapper.regions := by
  apply ABI.member
  rw [←List.getElem?_map,c.layout.1]
  rfl

private theorem agrees (c : Certificate s root req fmt op profile) (ok : ABI.Supplied c.wrapper a m)
    (reply : Document.Delivery c.wrapper a m out value answer heap)
    (second : ABI.Valid n (b.view 0)) (same : Reuses a heap b n) (enough : room a) :
    number fmt b n = number fmt a out := by
  have after_ : ABI.Valid out (a.view 0) :=
    (c.backing ok.args).imp_right (fun ⟨ptr,valid⟩ => ⟨ptr,reply.edits.valid valid⟩)
  unfold number
  rw [same.count]
  apply Library.Endian.congr_decode
  intro i hi
  have word_ := (width a).toNat_lt
  have index := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hi word_)
  have inside : i.toUInt64.toNat < (view a).length := by rw [index]; exact Nat.lt_of_lt_of_le hi enough
  have j : i.toUInt64.toNat < (view b).length := by simpa [view,same.descriptor] using inside
  have get := reply.views (first c) inside
  rw [inputByte after_ _ inside,←same.descriptor,←same.shared,inputByte second _ j,index] at get
  exact Option.some.inj get

private theorem live (valid : ABI.Valid m (a.view 0)) (ok : good a) (enough : room a) :
    Interleaving.valid m (view a) :=
  (backed valid).nonempty (Nat.lt_of_lt_of_le ok.1 enough)

variable {readRoot writeRoot : String}
variable (writer : Certificate s writeRoot writeReq fmt .write writeProfile) (reader : Certificate s readRoot readReq fmt .read readProfile)
variable (rt : C.Views.Runtime.Checked env.clang header) (one : Active env a.bigEndian header)
variable (two : Active env b.bigEndian header) (macros : C.Scalar.Helpers)
include rt one two

/-- Read the written field on the heap actually returned by the
    first C function, including its pointer-result publication. -/
theorem readAfterWrite (ok : ABI.Supplied writer.wrapper a m) (valid : good a) (enough : room a) (fit : fits a)
    (call : ABI.linked writer.code.product env header macros fuel a m.regions = .returned answer heap)
    (next : ABI.Supplied reader.wrapper b n) (same : Reuses a heap b n) :
    reader.Publishes env header macros b n n 0 (data a) := by
  have reply := (writer.write rt one macros ok valid enough fit).1.replies call
  have eq := agrees writer ok reply (reader.backing next.args) same enough
  have recovered : number fmt a (updated fmt a m) = (data a).toNat :=
    Library.Endian.read_after_write (live (writer.backing ok.args) valid enough) rfl enough fit
  have out := (reader.read rt two macros next (same.good valid) (same.room enough)).1
  rwa [eq,recovered,show (data a).toNat.toUInt64 = data a from UInt64.ofNat_toNat] at out

/-- Writing the payload returned from a read updates only the
    writer's public result locations. Its worker returns the exact
    post-read memory, including all original bytes in the field. -/
theorem writeAfterRead (ok : ABI.Supplied reader.wrapper a m) (valid : good a) (enough : room a)
    (call : ABI.linked reader.code.product env header macros fuel a m.regions = .returned answer heap)
    (given : received a heap 1 answer = some (data b))
    (next : ABI.Supplied writer.wrapper b n) (same : Reuses a heap b n) :
    writer.Publishes env header macros b n n 0 (width b) := by
  obtain ⟨out,limit⟩ := reader.read rt one macros ok valid enough
  have reply := out.replies call
  have eq := agrees reader ok reply (writer.backing next.args) same enough
  have byte_ := Option.some.inj (given.symm.trans (payload reply))
  have x : (data b).toNat = number fmt b n := by rw [byte_,UInt64.toNat_ofNat_of_lt' limit,eq]
  have room_ := same.room enough
  have good_ := same.good valid
  have source := live (writer.backing next.args) good_ room_
  have capacity : fits b := by rw [fits,x]; exact Library.Endian.fits ..
  have synced : updated fmt b n = n := by
    rw [updated,x]
    exact Library.Endian.write_after_read source rfl room_
  have ret := (writer.write rt two macros next good_ room_ capacity).1
  rwa [synced] at ret

end ViveProofs.Renderer.Views.Services.Endian
