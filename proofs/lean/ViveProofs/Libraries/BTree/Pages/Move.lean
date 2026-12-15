-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordCopy.Worker

namespace ViveProofs.Libraries.BTree.Pages

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
open WordCopy (Copied)

/-- A key run and its edges are stored in parallel rows of a
    twenty-word page. Shifting moves just the right edges.
    Slicing includes the first edge only for internal pages. -/
structure Fits (w : Indices) (src dst n : Nat) : Prop where
  width : w.size < UInt64.size
  left : src+11+n ≤ w.size
  right : dst+11+n ≤ w.size

structure Moved (w u : Indices) (src dst n off edges : Nat) : Prop where
  run : ∃ v, Copied w v (src+1) (dst+1) 0 n ∧ Copied v u (src+off) (dst+off) 0 edges

abbrev Shifted (w u : Indices) (src dst n : Nat) := Moved w u src dst n 11 n
abbrev Sliced (w u : Indices) (src dst n first : Nat) :=
  Moved w u src dst n 10 (if first=0 then 0 else n+1)

namespace Moved

variable {w u : Indices} (x : Moved w u src dst n off edges)

include x

theorem same : w.Same u := by
  obtain ⟨_,a,b⟩ := x.run
  exact ⟨b.id_.trans a.id_,b.size.trans a.size⟩

theorem key (low : i < n) (gap : 1+n ≤ off) : u.map (dst+1+i) = w.map (src+1+i) := by
  obtain ⟨_,a,b⟩ := x.run
  exact (b.outside _ (by unfold WordCopy.region;omega)).trans (a.entry _ (by omega) low)

theorem edge (low : i < edges) (safe : src+off+i < dst+1 ∨ dst+1+n ≤ src+off+i) :
    u.map (dst+off+i) = w.map (src+off+i) := by
  obtain ⟨_,a,b⟩ := x.run
  exact (b.entry i (by omega) low).trans (a.outside _ (by unfold WordCopy.region;omega))

theorem kept (left : i < dst+1 ∨ dst+1+n ≤ i) (right : i < dst+off ∨ dst+off+edges ≤ i) :
    u.map i = w.map i := by
  obtain ⟨_,a,b⟩ := x.run
  exact (b.outside _ (by unfold WordCopy.region;omega)).trans (a.outside _ (by unfold WordCopy.region;omega))

end Moved

def fields (w : Indices) (src dst n : Nat) := #[w.slot,reg src,reg dst,reg n]

theorem copy (t : Target p) (g : WordCopy.Layout t.proc)
    (site : q.code[pc]? = some (.step (.call t.name [] args []) yes no))
    {w : Indices} (width : w.size < UInt64.size) (fit : WordCopy.fits w src dst n)
    (pass : gatherArgs (packed len s) args = fields w src dst n)
    (reply : ∀ u : Indices, Restoration (packed len s) args (fields u src dst n) (packed len (s.set 0 u.slot)))
    (next : ∀ u, Copied w u src dst 0 n → At p pol q len yes m (s.set 0 u.slot) P) :
    At p pol q len pc m s P := by
  have a := fit.1
  have b := fit.2
  let x : WordCopy.Input := ⟨w,src,dst,n,width,by omega,by omega,by omega⟩
  obtain ⟨_,_,_,_,ran,u,rfl,rfl,h⟩ := WordCopy.worker (p:=p) (pol:=pol) (m:=m) g x
  cases h with
  | denied bad => exact (bad fit).elim
  | done _ move => exact At.call t site (fun s => s.set 0 u.slot) ran pass (reply u) (next u move)

end ViveProofs.Libraries.BTree.Pages
