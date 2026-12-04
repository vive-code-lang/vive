-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Copy

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
open Vive.Core.Native
variable {p : SliceCycle c g} {j : Job} {s : Slots} {base : Bases} {m : Memory}

/-- A slice element pointer names the same allocation. The next local
    assignment reads that allocation before the destination is changed. -/
private theorem snapshot {t : Slots} (h : j.Fits m) (hit : k < j.count)
    (width : j.width = g.width) (pos : Progress p.toCounter j t (j.index k))
    (src : t[p.src]? = some (some (.descriptor j.src))) (slot : p.ref < t.size)
    (region : (j.prefix m k)[j.src.region]? = some data)
    (room : j.pos j.src+k*j.width+p.shape.layout.size ≤ data.size) :
    ∃ loan, let buf := ObjectC.temporary .whole p.shape data (j.pos j.src+k*j.width) (fun _ => 0)
      Path c base ⟨p.start,t,j.prefix m k⟩
        ⟨p.store,(t.set! p.ref (some loan)).set! p.temp (some (decode c.worker.vars p.tmp buf)),j.prefix m k⟩ := by
  let v : View := ⟨j.src.region,j.src.position (j.index k) g.width,1⟩
  let u := t.set! p.ref (some (.descriptor v))
  have read : Path c base ⟨p.start,t,j.prefix m k⟩ ⟨p.next,u,j.prefix m k⟩ := by
    apply walkLocal p.refRead
    rw [Locals.Block.eval,Arrays.item_incoming rfl src (pos.index base)]
    have lt : j.index k < j.src.length := UInt64.lt_iff_toNat_lt.mpr <|
      Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp (index_lt hit)) (UInt64.le_iff_toNat_le.mp h.source.limit)
    simp [lt,Locals.write,slot,u,v]
  refine ⟨.descriptor v,read.trans ?_⟩
  apply walkLocal p.read
  have pointer : u[p.ref]? = some (some (.descriptor v)) := by
    simp [u,slot,Array.set!_eq_setIfInBounds]
  have at_ : v.start.toNat = j.pos j.src+k*j.width := by
    simpa [v,width] using position h.source hit
  have fit : p.temp < u.size := by simpa [u] using pos.temp
  have extent : v.start.toNat+0+g.width ≤ data.size := by simpa [at_,p.width] using room
  rw [Locals.copy_incoming (src := ⟨p.ref,true,0,p.ty⟩) (v := v) rfl pointer rfl region extent]
  simp [Locals.write,fit,Locals.copyAt,decode,p.tKind,p.aggregate,at_,
    ObjectC.temporary,ObjectC.copies,Copies.whole_apply,p.width]
  rfl

/-- The borrowed reference and the materialized value have separate private homes. -/
private theorem sliceTransfer (h : j.Fits m) (width : j.width = g.width)
    (src : s[p.src]? = some (some (.descriptor j.src))) (home : p.ref < s.size) :
    Transfer p.toCounter j base [p.temp,p.ref] s (j.prefix m) := by
  intro k t hit pos origin size
  have fresh := p.distinct
  have fits := p.width.trans width.symm
  obtain ⟨data,item,region,room,original,stored⟩ := sourceRow (mode := .whole) p.printable p.plain h hit fits
  have slot : p.ref < t.size := by omega
  obtain ⟨loan,read⟩ := snapshot (base := base) h hit width pos (origin.trans src) slot region room
  let buf := ObjectC.temporary .whole p.shape data (j.pos j.src+k*j.width) (fun _ => 0)
  let d := decode c.worker.vars p.tmp buf
  let loaded := (t.set! p.ref (some loan)).set! p.temp (some d)
  have next := (pos.changed loan slot ⟨fresh.1,fresh.2.1,fresh.2.2.1⟩).read d
  have got : Machine.get c.worker.vars loaded p.tmp = some d := by
    simp [Machine.get,p.tHome,loaded,Array.set!_eq_setIfInBounds,pos.temp]
  have incoming := decoded_input (base := base) stored ObjectC.temporary_size
    p.tempDirect p.tKind got
  have wr := step_write (yes := p.inc) (g := ⟨⟨g.dst,Bulk.load g.index⟩,p.failWrite⟩)
    p.printable p.plain h hit fits (next.index base) next.output original incoming
  have write : Path c base ⟨p.store,loaded,j.prefix m k⟩ ⟨p.inc,loaded,j.prefix m (k+1)⟩ := by
    apply walk p.write
    simp only [Block.eval,← p.width,loaded,wr,Option.map]
  have outside : Outside [p.temp,p.ref] t loaded := by
    intro i hi
    have ne : i ≠ p.temp ∧ i ≠ p.ref := by simpa using hi
    simp [loaded,Array.set!_eq_setIfInBounds,Array.setIfInBounds,slot,pos.temp,Ne.symm ne.1,Ne.symm ne.2]
  have stays := outside p.src (by simp [Ne.symm fresh.2.2.2.1,Ne.symm p.fresh.2.2.2.2.2.1])
  exact ⟨loaded,read.trans write,next,stays.symm.trans origin,by simpa [loaded] using size,outside⟩

def SliceReady (p : SliceCycle c g) (base : Bases) (f : Frame) :=
  ∃ j : Job, j.width = g.width ∧ Progress p.toCounter j f.slots j.first ∧
    f.slots[p.src]? = some (some (.descriptor j.src)) ∧ p.ref < f.slots.size ∧
    (j.accepts base → j.Fits f.heap)

theorem SliceReady.shortcut {p : SliceCycle c g} (ready : SliceReady p base f) :
    Shortcut c g base [p.temp,p.ref] f.slots f.heap := by
  obtain ⟨j,width,pos,src,slot,geo⟩ := ready
  exact moveShortcut p.copy (pos.job src width) pos geo (fun fit => sliceTransfer fit width src slot)

end ViveProofs.Renderer.Objects.Bulk
