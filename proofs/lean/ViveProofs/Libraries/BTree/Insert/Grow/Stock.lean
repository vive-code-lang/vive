-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Grow.Model
import ViveProofs.Libraries.BTree.Insert.Available

namespace ViveProofs.Libraries.BTree.Insert.Grow

open Vive.Core Reference Pages
open Resident.Stable (Indices)
variable {w : Indices} {v : Arena} {t : Part}

theorem extent (e : Extent w i) : Extent (words w n) i :=
  ⟨e.positive,e.aligned,by rw [count];have := e.size;omega⟩

theorem live (g : Live w h t) : Live (words w n) h t := by
  induction g with
  | gap => exact .gap
  | node hdr read enough _ ih =>
    exact .node ⟨extent hdr.toExtent,hdr.bound,(same _ _ _).trans hdr.count,
      fun yes => (same _ _ _).trans (hdr.marker yes)⟩
      (read.moved (fun _ _ => same _ _ _) (fun _ _ _ => same _ _ _))
      (by simpa using enough) ih

theorem pool (p : Pool w xs s) (fit : n < UInt64.size) : Pool (words w n) xs s := by
  have chain : ∀ xs top, Pages.Chain w 0 xs top → Pages.Chain (words w n) 0 xs top := by
    intro xs top h
    induction h with
    | nil => exact .nil
    | cons a link _ tail => exact .cons (extent a) ((same _ _ _).trans link) tail
  exact ⟨by rw [count];have := p.width;omega,by rw [count];have := p.capacity;omega,p.count,
    fun i hit => ⟨extent (p.area i hit).1,(p.area i hit).2⟩,p.unique,chain _ _ p.chain⟩

theorem capacity (ok : possible v) : (entries v ok).cells.size=target v := by
  change (IndexedBuffer.extend v.cells (target v) none).size=_
  rw [size,Nat.max_eq_right (Nat.le_of_lt (larger v))]

theorem total (ok : possible v) : 20*((entries v ok).cells.size/4+3) ≤ (entries v ok).nodes.size := by
  rw [capacity]
  change _ ≤ (words v.nodes (pages v)).size
  rw [count]
  unfold pages Vacancy.Words.regions
  omega

theorem nodeStock (g : Stock v t h s) (ok : possible v) : Stock (nodes v ok) t h s := by
  have p := pool g.pool (space ok)
  have r : Root (words v.nodes (pages v)) t h := ⟨live g.root.live,by simpa using g.root.branch,g.root.distinct⟩
  have room : 20*(v.cells.size/4+3) ≤ (words v.nodes (pages v)).size := by
    rw [count];have := g.reserved;omega
  exact ⟨⟨r,g.addr,g.length,g.keys⟩,p,room,g.top,g.free⟩

theorem linkStock (g : Stock v t h s) (ok : possible v) : Stock (links v ok) t h s := by
  have a := nodeStock g ok
  exact ⟨⟨a.root,a.addr,a.length,a.keys⟩,a.pool,a.reserved,a.top,a.free⟩

theorem entryStock (g : Stock v t h s) (ok : possible v) : Stock (entries v ok) t h s := by
  have a := nodeStock g ok
  exact ⟨⟨a.root,a.addr,a.length,⟨a.keys.bound,a.keys.at_⟩⟩,a.pool,total ok,a.top,a.free⟩

end ViveProofs.Libraries.BTree.Insert.Grow
