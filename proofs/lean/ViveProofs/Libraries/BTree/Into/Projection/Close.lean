-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Projection.Open
import ViveProofs.Libraries.BTree.Into.Drop

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Projection

namespace Pairs

def code : List Instr :=
  [.step (.unpack 0 [1]) 1 1,
   .ret true]

theorem worker (g : Body q code 0) (item : Value) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[some (wrap item),none]) m true #[none,some item] m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start g (n:=2) (s:=Bank.empty.set 0 (some (wrap item))) ?_ rfl
  refine Records.unpack (g.site 0) [item] rfl ?_
  exact At.finish (g.site 1) #[none,some item] rfl ⟨rfl,rfl,rfl⟩

end Pairs

namespace Release

def code (target : String) : List Instr :=
  [.step (.unpack 0 [1]) 1 1,
   .step (.call target [] [1] []) 2 3,
   .ret true,
   .step (.pack 0 [1]) 4 4,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 1 (fun f => PLift (Body f Empty.code 7))
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 1 code 1 (fun f => body? f Empty.code 7)

theorem worker (g : Layout p q) (ok : Consuming v s x) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[some (image v s x)]) m (!decide x.live)
      #[(Empty.finish v s x).map wrap] (Empty.result v x m) := by
  obtain ⟨_,ran⟩ := Empty.worker (p:=p) (pol:=pol) (m:=m) g.inner.down ok
  let val := value v s x
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=2) (s:=Bank.empty.set 0 (some (wrap val))) ?_ rfl
  refine Records.unpack (g.body.site 0) [val] rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 1 (Empty.finish v s x)) ran rfl (by exact Nat.le_refl 1) (restore_set (by simp) rfl) ?_
  by_cases live : x.live
  · simp only [Empty.finish,live,decide_true,↓reduceIte,Bool.not_true]
    refine Records.pack (g.body.site 3) [val] rfl ?_
    exact At.finish (g.body.site 4) #[some (wrap val)] rfl ⟨rfl,rfl,rfl⟩
  · simp only [Empty.finish,live,decide_false,↓reduceIte,Bool.not_false]
    exact At.finish (g.body.site 2) #[none] rfl ⟨rfl,rfl,rfl⟩

end Release

namespace Dispose

def code (target : String) : List Instr :=
  [.step (.unpack 0 [1]) 1 1,
   .step (.call target [] [1] []) 2 3,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 1 (Drop.Layout p)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 1 code 1 (Drop.inspect p)

theorem worker (g : Layout p q) (fit : Fits v z) (ok : Consuming v s x) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[some (image v s x)]) m true #[none] (Drop.finish v x m) := by
  obtain ⟨_,ran⟩ := Drop.worker (m:=m) (pol:=pol) g.inner fit ok
  let val := value v s x
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=2) (s:=Bank.empty.set 0 (some (wrap val))) ?_ rfl
  refine Records.unpack (g.body.site 0) [val] rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 1 none) ran rfl (by exact Nat.le_refl 1) (restore_set (by simp) rfl) ?_
  exact At.finish (g.body.site 2) #[none] rfl ⟨rfl,rfl,rfl⟩

end Dispose

end Projection

end Into

end ViveProofs.Libraries.BTree
