-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Numbers
import ViveProofs.Renderer.Objects.Bulk.Geometry

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Core Native Reference.ObjectCodec
open C.Objects (View Guard)
open C.Objects.Machine (Vars Slots Datum Bases)
open Native.ObjectC.Machine (bits)
variable {s : ObjectShape} {vars : Vars} {cells : Slots} {base : Bases}
variable {tmp : C.Scalar.Place} {g : Guard} {m : C.Objects.Memory} {v : View}

/-- Loading a temporary and immediately staging the same C value for
    a write preserves its bits, including signed and floating payloads. -/
theorem decoded_input (stored : Stored buf s 0 item) (width : buf.size = s.layout.size)
    (direct : ¬(tmp matches .field ..))
    (storage : C.Objects.Machine.numeric vars tmp = (ObjectC.stage s).map C.Objects.Machine.ctype)
    (seen : C.Objects.Machine.get vars cells tmp = some (C.Objects.Machine.decode vars tmp buf)) :
    ObjectC.Incoming (C.Objects.Machine.env vars cells base) tmp s item := by
  open C.Objects.Machine in
  unfold ObjectC.Incoming
  cases st : ObjectC.stage s with
  | none =>
    simp only [st,Option.map_none] at storage
    simp only [C.Objects.Machine.decode,storage] at seen
    exact ⟨buf,by simp [env,aggregate,seen],by omega,stored.raw⟩
  | some kind =>
    cases s <;> try contradiction
    simp only [st,Option.map_some'] at storage
    have read := stored.decoded
    rw [read_scalar,←width,←ObjectC.load_gather] at read
    let raw := bits kind (C.Objects.load buf 0 buf.size)
    have carrier : Carrier item raw := ObjectC.Machine.fromScalar st read
    have normal := ObjectC.Machine.normalized kind (C.Objects.load buf 0 buf.size)
    have lookup_ : C.Objects.Machine.lookup vars cells (.outer tmp) = C.Objects.Machine.scalar vars cells tmp := by
      cases tmp <;> first | rfl | contradiction
    refine ⟨⟨ctype kind,(ctype kind).convert raw.toNat⟩,raw,?_,carrier,normal.bits⟩
    simp only [C.Scalar.Expr.eval,env,lookup_,C.Objects.Machine.scalar,storage,seen,C.Objects.Machine.decode,
      converted,contents,bind,Option.bind,pure,raw,bits]

open C.Objects.Machine (object env)
variable {j : C.Objects.Bulk.Job} {mode : ObjectC.LoadMode}

private theorem inside (e : j.Extent m v) (hit : k < j.count) : ¬j.index k ≥ v.length := by
  have := UInt64.lt_iff_toNat_lt.mp (index_lt hit)
  have := UInt64.le_iff_toNat_le.mp e.limit
  rw [GE.ge,UInt64.le_iff_toNat_le]
  omega

/-- A successful load has the same representation as the corresponding
    element of the original source, even in a shared allocation. -/
theorem sourceRow (ok : ObjectC.Printable s) (plain : s.bytePlain)
    (h : j.Fits m) (hit : k < j.count) (width : s.layout.size = j.width) :
    ∃ data item, (j.prefix m k)[j.src.region]? = some data ∧
      j.pos j.src+k*j.width+s.layout.size ≤ data.size ∧
      Stored m[j.src.region]! s (j.pos j.src+k*j.width) item ∧
      Stored (ObjectC.temporary mode s data (j.pos j.src+k*j.width) (fun _ => 0)) s 0 item := by
  obtain ⟨data,at_,size,stable⟩ := source h hit
  let pos := j.pos j.src+k*j.width
  have fit : pos+s.layout.size ≤ data.size := by
    simpa [width,size,pos,Nat.succ_mul,Nat.add_assoc] using room h.source hit
  obtain ⟨item,decoded⟩ := Option.isSome_iff_exists.mp (plain_read ok.1 plain fit)
  let buf := ObjectC.temporary mode s data pos (fun _ => 0)
  have size_ : buf.size = s.layout.size := ObjectC.temporary_size
  have stored : Stored buf s 0 item := representation ok.1 (by omega)
    ((ObjectC.temporary_decode ok.1 fit).trans decoded)
  refine ⟨data,item,at_,fit,?_,stored⟩
  apply (representation ok.1 fit decoded).move ok.1
  intro b part _ seen
  have := part.inside
  exact (stable b (by omega)).symm.trans seen

open C.Objects C.Objects.Bulk in
/-- A plain object has no padding, so the copied row restores the exact last load. -/
theorem restored (ok : aligned s) (plain : s.bytePlain)
    (h : j.Fits m) (hit : k < j.count) (width : s.layout.size = j.width)
    (original : Stored m[j.src.region]! s (j.pos j.src+k*j.width) item)
    (saved : Stored temp s 0 item) (extent : temp.size = s.layout.size) :
    temp = j.row m (j.index k) := by
  let buf := j.row m (j.index k)
  have size_ : buf.size = j.width := by simp [buf,Job.row]
  have source := h.source.room
  have target := h.target.room
  unfold Job.size at source target
  have copy : Image Pattern (fetch buf) s 0 item := by
    apply original.raw.move ok
    intro i seen b old
    have := seen.inside
    have range := Nat.mul_le_mul_right j.width hit
    rw [Nat.succ_mul] at range
    have fit : (j.pos j.dst+k*j.width)+j.width ≤ (j.output m j.count).size := by simp [Job.output];omega
    simp only [fetch,buf,Job.row,position h.target hit]
    rw [memcpy_in (by omega) (by omega) (by simp; omega)]
    simp only [Job.output,Nat.add_assoc]
    rw [memcpy_in (by omega) (by omega) (by omega)]
    simpa [fetch,Nat.add_assoc] using old
  apply bytesEqual
  intro i
  by_cases inside : i < s.layout.size
  · exact saved.raw.agrees copy (plain_member ok plain (by omega) (by omega))
  change temp.data[i]? = buf.data[i]?
  exact (getElem?_neg temp.data i (by change ¬i < temp.size;omega)).trans
    (getElem?_neg buf.data i (by change ¬i < buf.size; omega)).symm

theorem step_read (ok : ObjectC.Printable s) (plain : s.bytePlain)
    (h : j.Fits m) (hit : k < j.count) (width : s.layout.size = j.width)
    (idx : (env vars cells base).word g.index = some (j.index k))
    (view : C.Objects.Machine.descriptor vars cells g.view = some j.src)
    (direct : ¬(tmp matches .field ..))
    (target : C.Objects.Machine.index vars tmp = some t)
    (storage : C.Objects.Machine.numeric vars tmp = (ObjectC.stage s).map C.Objects.Machine.ctype)
    (home : t < cells.size) :
    let d := C.Objects.Machine.decode vars tmp (j.row m (j.index k))
    ∃ item, object vars cells base (j.prefix m k)
      (.read tmp g s.layout.size (ObjectC.copies mode s) (ObjectC.block s).checks yes) =
        some ⟨yes,cells.set! t (some d),j.prefix m k⟩ ∧
      Stored m[j.src.region]! s (j.pos j.src+k*j.width) item ∧
      ObjectC.Incoming (env vars (cells.set! t (some d)) base) tmp s item := by
  obtain ⟨data,item,at_,fit,original,stored⟩ := sourceRow (mode := mode) ok plain h hit width
  let pos := j.pos j.src+k*j.width
  let buf := ObjectC.temporary mode s data pos (fun _ => 0)
  have size_ : buf.size = s.layout.size := ObjectC.temporary_size
  change Stored buf s 0 item at stored
  change pos+s.layout.size ≤ data.size at fit
  let d := C.Objects.Machine.decode vars tmp buf
  rw [← restored ok.1 plain h hit width original stored size_]
  refine ⟨item,?_,original,decoded_input stored size_ direct storage ?_⟩
  · have good := ObjectC.checks_exec (from_ := 0) (src := buf) ok (by omega)
    rw [stored.decoded] at good
    have addr : (j.src.position (j.index k) s.layout.size).toNat = pos := by
      rw [width,position h.source hit]
    change (env vars cells base).descriptor g.view = _ at view
    simp only [object,C.Objects.Command.exec,view,idx,C.Objects.read,if_neg (inside h.source hit),
      addr,at_,bind,pure,Option.bind,ObjectC.temporary_exec ok.1 fit]
    simp only [buf] at good
    simp [env,good,C.Objects.assign,C.Objects.Machine.publish,C.Objects.Machine.install,
      C.Objects.Machine.published,C.Objects.Machine.set,target,home,d,buf,guard]
  · simp [C.Objects.Machine.get,target,home,d,Array.set!_eq_setIfInBounds]

/-- A store of the decoded member pattern advances exactly one element.
    The operation preserves the entire slot file and every other region. -/
theorem step_write (ok : ObjectC.Printable s) (plain : s.bytePlain)
    (h : j.Fits m) (hit : k < j.count) (width : s.layout.size = j.width)
    (idx : (env vars cells base).word g.index = some (j.index k))
    (view : C.Objects.Machine.descriptor vars cells g.view = some j.dst)
    (value : Stored m[j.src.region]! s (j.pos j.src+k*j.width) item)
    (incoming : ObjectC.Incoming (env vars cells base) tmp s item) :
    object vars cells base (j.prefix m k)
      (.write tmp g s.layout.size (ObjectC.stage s) (ObjectC.block s).moves yes) =
        some ⟨yes,cells,j.prefix m (k+1)⟩ := by
  let pos := j.pos j.dst+k*j.width
  have fit : pos+s.layout.size ≤ (j.output m k).size := by
    simpa [width,C.Objects.Bulk.Job.output,pos,Nat.succ_mul,Nat.add_assoc] using room h.target hit
  have step_ : Update Pattern s pos item (j.output m k) (j.output m (k+1)) := by
    simp only [pos,C.Objects.Bulk.Job.output,←width]
    exact Copying.prefix_update ok.1 plain (by rw [width]; exact room h.source hit)
      (by rw [width]; exact room h.target hit) (by rw [width]; exact value.raw)
  have write := (encode_iff ok.1 (value.raw.forget 0) fit).mpr step_
  have addr : (j.dst.position (j.index k) s.layout.size).toNat = pos := by
    rw [width,position h.target hit]
  change (env vars cells base).descriptor g.view = _ at view
  obtain ⟨buf,actual,wide,bits_⟩ := incoming.materialized
  simp only [object,C.Objects.Command.exec,view,idx,C.Objects.write,if_neg (inside h.target hit),addr,actual,
    destination h,bind,pure,Option.bind,ObjectC.store_exec ok.1 wide fit bits_,write,
    C.Objects.save,C.Objects.Machine.publish,C.Objects.Machine.install,advance h]

end ViveProofs.Renderer.Objects.Bulk
