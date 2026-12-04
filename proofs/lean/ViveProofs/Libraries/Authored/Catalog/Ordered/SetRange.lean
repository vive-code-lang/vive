-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Shared
import ViveProofs.Libraries.BTree.Shared.Method

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

namespace SetRange

open BTree.Range BTree.Shared.SetRange
open Ordered.Shared (Source Single Position)

def openOne (x : Single k) (b : Bool) :=
  x.toBudget.spec (args x.v (one x.bound) ⟨0,0⟩ none) fun ok dst m =>
    ∃ i out, Range.Window (One.low x.bound b) (One.high x.bound b) i ∧ ok = out.isSome ∧ dst = args x.v (one x.bound) i out ∧
      AcquiredBoth x.v i x.policy x.mem (Traversal.needed x.v x.z) out m

def step (x : Position k) (b : Bool) :=
  x.toBudget.spec (readArgs x.v x.cut x.paths none) fun ok dst m =>
    let y := x.cut.next b
    ∃ out, ok = decide x.cut.live ∧ dst = readArgs x.v y out (item x.v x.cut b) ∧
      m = x.mem ∧ Range.Ready x.v y out ∧ Shift.Update x.paths out x.cut b

def model : (op : Range.Method) → Keyed.Model (Source op)
  | .all => fun _ x =>
      let i := All.whole x.v
      x.toBudget.spec (args x.v .all i none) fun ok dst m => ∃ t, ok = t.isSome ∧ dst = args x.v .all i t ∧
        AcquiredBoth x.v i x.policy x.mem (Traversal.needed x.v x.z) t m
  | .lower => fun _ x => openOne x false
  | .upper => fun _ x => openOne x true
  | .full => fun _ x =>
      let input := both x.lo x.hi
      x.toBudget.spec (args x.v input ⟨0,0⟩ none) fun ok dst m =>
        ∃ i t, Range.Window (some x.lo) (some x.hi) i ∧ ok = t.isSome ∧ dst = args x.v input i t ∧
          Both.Receipt x.lo x.hi i x.policy x.mem (Traversal.needed x.v x.z) t m
  | .front => fun _ x => step x false
  | .back => fun _ x => step x true
  | .clone => fun _ x =>
      x.toBudget.spec (copyArgs x.v x.cut x.paths none) fun ok dst m =>
        ∃ t, ok = t.isSome ∧ dst = copyArgs x.v x.cut x.paths t ∧ Clone.Response x.v x.cut x.paths x.policy x.mem t m

theorem one_ (w : Layout p q k (side b)) (x : Single k) : (openOne x b).run p q := by
  have g : Layout p q x.v.projection (side b) := by rw [x.order]; exact w
  obtain ⟨i,pos⟩ := Range.Window.choose (One.low x.bound b) (One.high x.bound b)
  obtain ⟨n,_,_,ran,spec⟩ := single (pol:=x.policy) (m:=x.mem) g x.bound x.tree pos
  exact ⟨n,_,_,_,ran,i,_,pos,rfl,rfl,spec⟩

theorem advance (w : Layout p q k (end_ b)) (x : Position k) : (step x b).run p q := by
  obtain ⟨n,t,ran,spec⟩ := next (pol:=x.policy) (m:=x.mem) w x.ready
  exact ⟨n,_,_,_,ran,t,rfl,rfl,rfl,spec⟩

theorem applies (op : Range.Method) (w : Layout p q k op) (x : Source op k) : (model op k x).run p q := by
  cases op with
  | all =>
    obtain ⟨n,t,_,ran,spec⟩ := all (pol:=x.policy) (m:=x.mem) w x.tree
    exact ⟨n,_,_,_,ran,t,rfl,rfl,spec⟩
  | lower => exact one_ w x
  | upper => exact one_ w x
  | full =>
    have g : Layout p q x.v.projection .full := by rw [x.order]; exact w
    obtain ⟨i,pos⟩ := Range.Window.choose (some x.lo) (some x.hi)
    obtain ⟨n,t,_,ran,spec⟩ := bound (pol:=x.policy) (m:=x.mem) g x.tree pos
    exact ⟨n,_,_,_,ran,i,t,pos,rfl,rfl,spec⟩
  | front => exact advance w x
  | back => exact advance w x
  | clone =>
    obtain ⟨n,t,_,ran,spec⟩ := clone (pol:=x.policy) (m:=x.mem) w x.ready
    exact ⟨n,_,_,_,ran,t,rfl,rfl,spec⟩

def info (op : Range.Method) : Description :=
  let label := match op with
    | .all => "all"
    | .full => "bound"
    | .lower | .upper => "single"
    | .front | .back => "next"
    | .clone => "clone"
  { (Ordered.Shared.info op) with name := "BTree.Shared.SetRange." ++ label }

def rule (op : Range.Method) (rs : List Record) (ty : Ty) :=
  keyed rs ty (info op) (model op) (fun p q pr => BTree.Shared.SetRange.inspect p q pr op) (applies op)

end SetRange

end ViveProofs.Libraries.Authored.Catalog.Ordered
