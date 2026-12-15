-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Traverse
import ViveProofs.Renderer.Objects.Bulk.Element

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable {p : Cycle c g} {j : Job} {s : Slots} {base : Bases} {m : Memory}

/-- The accepted helper leaves the final private load, including a slice
    pointer if present, in exactly its last scalar representation. -/
def recovered (p : Counter c g) (ref : Option Nat) (j : Job) (m : Memory) (i : UInt64) (s : Slots) :=
  let slots := ref.elim s fun r => s.set! r (some (.descriptor ⟨j.src.region,j.src.position i j.width,1⟩))
  slots.set! p.temp (some (decode c.worker.vars p.tmp (j.row m i)))

abbrev Copy (p : Counter c g) (ref : Option Nat) (j : Job) (m : Memory) (base : Bases) (s : Slots) :=
  Laps p j base s j.count (fun k => recovered p ref j m (j.index k)) (j.prefix m)

private theorem lastLoad (p : Counter c g) (j : Job) (m : Memory) (ref : Option Nat) (s : Slots) (k : Nat) :
    let state := latch p j fun k => recovered p ref j m (j.index k)
    state (k+1) (state k s) = state (k+1) s := by
  cases ref <;> apply Array.ext_getElem? <;> intro i
  all_goals
    simp only [latch,recovered,Option.elim_none,Option.elim_some,Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds,Array.size_setIfInBounds]
    split <;> simp_all

theorem Copy.finish {p : Counter c g} (copy : Copy p ref j m base s) (start : Progress p j s j.first) (fit : j.Fits m) :
    let slots := (recovered p ref j m (j.stop-1) s).set! p.cursor (some (.number j.stop))
    Path c base ⟨g.header,s,m⟩ ⟨g.finish,slots,j.prefix m j.count⟩ := by
  have size (k) : (recovered p ref j m (j.index k) s).size = s.size := by cases ref <;> simp [recovered]
  have nonempty : 0 < j.count := by
    have := UInt64.lt_iff_toNat_lt.mp fit.nonempty
    unfold Job.count; omega
  have last : j.index (j.count-1) = j.stop-1 := by
    have limit := index_count fit
    rw [←Nat.sub_add_cancel nonempty,index_succ] at limit
    rw [←limit,UInt64.add_sub_cancel]
  have seen := Laps.through copy (Nat.le_refl _) size (lastLoad p j m ref s) start (j.count-1) (by omega)
  simp only [latch,Nat.sub_add_cancel nonempty,index_count fit,prefix_zero fit,last] at seen
  obtain ⟨path,pos,_⟩ := seen
  have final := walk (base := base) (m := j.prefix m j.count) p.again pos.branch
  rw [if_neg (show ¬ j.stop < j.stop by simp [UInt64.lt_iff_toNat_lt])] at final
  exact path.trans final

private theorem copyTransfer (fit : j.Fits m) (width : j.width = g.width)
    (src : s[p.src]? = some (some (.descriptor j.src))) : Copy p.toCounter none j m base s := by
  intro k t hit pos source _
  have view := descriptorAt p.sHome (source.trans src)
  have size := p.width.trans width.symm
  let d := decode c.worker.vars p.tmp (j.row m (j.index k))
  obtain ⟨item,rd,itemAt,image⟩ := step_read (mode := p.mode) (yes := p.store)
    (g := ⟨⟨g.src,Bulk.load g.index⟩,p.failRead⟩) p.printable p.plain fit hit size
    (pos.index base) view p.tempDirect p.tHome p.tKind pos.temp
  let loaded := t.set! p.temp (some d)
  have read : Path c base ⟨p.start,t,j.prefix m k⟩ ⟨p.store,loaded,j.prefix m k⟩ := by
    apply walk p.read
    simp only [Block.eval,← p.width,rd,Option.map,loaded,d]
  have next := pos.read p.staged d
  have wr := step_write (yes := p.inc) (g := ⟨⟨g.dst,Bulk.load g.index⟩,p.failWrite⟩)
    p.printable p.plain fit hit size (next.index base) next.output itemAt image
  have write : Path c base ⟨p.store,loaded,j.prefix m k⟩ ⟨p.inc,loaded,j.prefix m (k+1)⟩ := by
    apply walk p.write
    simp only [Block.eval,← p.width,loaded,wr,Option.map]
  refine ⟨read.trans write,next,?_⟩
  simpa [recovered,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,p.staged.1] using source

/-- The gate only needs a proof of the element traversal when it actually
    accepts the range. Different source representations can share this step. -/
theorem moveShortcut {q : Counter c g} (copy : g.action = .copy q.tmp ref)
    (job : g.job c.worker.vars s base = some j) (start : Progress q j s j.first)
    (geo : j.accepts base → j.Fits m)
    (body : j.Fits m → Copy q ref j m base s) : Shortcut c g base s m := by
  intro label
  simp only [Gate.enter,copy,job,bind,Option.bind]
  by_cases accept : j.accepts base
  · have fit := geo accept
    let out := (recovered q ref j m (j.stop-1) s).set! q.cursor (some (.number j.stop))
    refine ⟨⟨g.finish,out,j.prefix m j.count⟩,?_,(body fit).finish start fit⟩
    cases ref <;> simp [accept,out,recovered,Machine.set,guard,q.tHome,start.temp,
      put,q.iWord,q.iHome,start.live,Machine.converted,Vive.Core.Native.ObjectC.Machine.convert_word,
      Vive.Core.Native.ObjectC.Machine.word_cast]
  · exact ⟨_,by simp [accept],0,rfl⟩

theorem copyShortcut (ready : Ready p base f) : Shortcut c g base f.slots f.heap := by
  obtain ⟨j,width,pos,src,geo⟩ := ready
  exact moveShortcut p.copy (pos.job src width) pos geo (fun fit => copyTransfer fit width src)

end ViveProofs.Renderer.Objects.Bulk
