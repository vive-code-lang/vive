-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Traverse
import ViveProofs.Renderer.Objects.Bulk.Element

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable {p : Cycle c g} {j : Job} {s : Slots} {base : Bases} {m : Memory}

private theorem copyTransfer (fit : j.Fits m) (width : j.width = g.width)
    (src : s[p.src]? = some (some (.descriptor j.src))) : Transfer p.toCounter j base [p.temp] s (j.prefix m) := by
  apply Transfer.single p.staged
  intro k t hit pos source
  have view := descriptorAt p.sHome (source.trans src)
  have size := p.width.trans width.symm
  obtain ⟨d,item,rd,itemAt,image⟩ := step_read (mode := p.mode) (yes := p.store)
    (g := ⟨⟨g.src,Bulk.load g.index⟩,p.failRead⟩) p.printable p.plain fit hit size
    (pos.index base) view p.tempDirect p.tHome p.tKind pos.temp
  let loaded := t.set! p.temp (some d)
  have read : Path c base ⟨p.start,t,j.prefix m k⟩ ⟨p.store,loaded,j.prefix m k⟩ := by
    apply walk p.read
    simp only [Block.eval,← p.width,rd,Option.map,loaded]
  have next := pos.read p.staged d
  have wr := step_write (yes := p.inc) (g := ⟨⟨g.dst,Bulk.load g.index⟩,p.failWrite⟩)
    p.printable p.plain fit hit size (next.index base) next.output itemAt image
  have write : Path c base ⟨p.store,loaded,j.prefix m k⟩ ⟨p.inc,loaded,j.prefix m (k+1)⟩ := by
    apply walk p.write
    simp only [Block.eval,← p.width,loaded,wr,Option.map]
  exact ⟨d,read.trans write⟩

/-- The gate only needs a proof of the element traversal when it actually
    accepts the range. Different source representations can share this step. -/
theorem moveShortcut {q : Counter c g} (copy : g.fill = none)
    (job : g.job c.worker.vars s base = some j) (start : Progress q j s j.first)
    (geo : j.accepts base → j.Fits m)
    (body : j.Fits m → Transfer q j base temps s (j.prefix m)) : Shortcut c g base temps s m := by
  intro label
  simp only [Gate.enter,copy,job,bind,Option.bind]
  by_cases accept : j.accepts base
  · have fit := geo accept
    obtain ⟨b,path,eq⟩ := (body fit).finish start (prefix_zero fit) (index_count fit)
    exact .inr ⟨by simp,_,b,_,by simp [accept,start.assign],path,eq⟩
  · exact .inl ⟨_,by simp [accept],0,rfl⟩

theorem copyShortcut (ready : Ready p base f) : Shortcut c g base [p.temp] f.slots f.heap := by
  obtain ⟨j,width,pos,src,geo⟩ := ready
  exact moveShortcut p.copy (pos.job src width) pos geo (fun fit => copyTransfer fit width src)

end ViveProofs.Renderer.Objects.Bulk
