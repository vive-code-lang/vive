-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Grow.Extend
import ViveProofs.Libraries.BTree.Insert.Grow.Code

namespace ViveProofs.Libraries.BTree.Insert.Grow

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena}

def target (v : Arena) := max (v.cells.size * 2) 4
def pages (v : Arena) := Vacancy.Words.regions (target v)*20
abbrev limit := 9223372036854775807
def possible (v : Arena) := v.cells.size ≤ limit ∧ Vacancy.Words.fits (target v)

theorem larger (v : Arena) : v.cells.size < target v := by unfold target;omega

theorem width (ok : v.cells.size ≤ limit) : target v < UInt64.size := by
  unfold limit at ok
  unfold target UInt64.size
  omega

theorem space (ok : possible v) : pages v < UInt64.size := by
  have nonzero : target v≠0 := by have := larger v;omega
  simpa [Vacancy.Words.words,pages,nonzero] using Vacancy.Words.allowed ok.2

def nodes (v : Arena) (ok : possible v) : Arena :=
  {v with nodes:=words v.nodes (pages v), words:=by rw [count];have := space ok;have := v.words;omega}

def links (v : Arena) (ok : possible v) : Arena :=
  {nodes v ok with links:=words v.links (target v)}

def entries (v : Arena) (ok : possible v) : Arena :=
  {links v ok with toStore:=store v.toStore (target v) (width ok.1)}

def ask (pol : RunPolicy) (m : Memory) (n old : Nat) :=
  if n ≤ old then (true,m) else Reference.request pol m (n-old)

/-- Successful earlier growth remains in place when a later
    request fails. Retrying can reuse those arenas. -/
inductive Receipt (v : Arena) (pol : RunPolicy) (m : Memory) : Bool → Arena → Memory → Prop where
  | overflow (bad : ¬possible v) : Receipt v pol m false v m
  | noNodes (ok : possible v) (refused : ask pol m (pages v) v.nodes.size = (false,after)) :
      Receipt v pol m false v after
  | noLinks (ok : possible v) (node : ask pol m (pages v) v.nodes.size = (true,a))
      (refused : ask pol a (target v) v.links.size = (false,after)) : Receipt v pol m false (nodes v ok) after
  | noEntries (ok : possible v) (node : ask pol m (pages v) v.nodes.size = (true,a))
      (link : ask pol a (target v) v.links.size = (true,b)) (refused : ask pol b (target v) v.cells.size = (false,after)) :
      Receipt v pol m false (links v ok) after
  | done (ok : possible v) (node : ask pol m (pages v) v.nodes.size = (true,a))
      (link : ask pol a (target v) v.links.size = (true,b)) (slots : ask pol b (target v) v.cells.size = (true,after)) :
      Receipt v pol m true (entries v ok) after

def args (v : Arena) (n : Nat) := #[v.nodes.slot,v.links.slot,some v.entries,reg n]
def post (v : Arena) (pol : RunPolicy) (m : Memory) : Post :=
  fun b ys after => ∃ out, ys=args out v.cells.size ∧ Receipt v pol m b out after

end ViveProofs.Libraries.BTree.Insert.Grow
