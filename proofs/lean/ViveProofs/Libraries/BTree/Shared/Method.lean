-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Method
import ViveProofs.Libraries.BTree.Shared.Set.Range

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

inductive Mode where | range_ | iter (f : Iter.Form)
  deriving DecidableEq

inductive Op where | range_ (reader : Range.Method) | iter (f : Iter.Form) (reader : Iter.Method)
  deriving DecidableEq

def Op.name : Op → String
  | .range_ r => SetRange.name r
  | .iter f r => Iter.name f r

abbrev Op.mode : Op → Mode
  | .range_ _ => .range_
  | .iter f _ => .iter f

def ops : List Op := Range.methods.map Op.range_ ++ Iter.methods.map (fun (f,r) => Op.iter f r)

abbrev Op.Impl (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : Op → Type
  | .range_ r => SetRange.Layout p q pr r
  | .iter f r => Iter.Impl p q f r

def Op.read (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : (k : Op) → Option (k.Impl p q pr)
  | .range_ r => SetRange.inspect p q pr r
  | .iter f r => Iter.inspect p q f r

abbrev endpoint : Mode → Bool → Op
  | .range_,b => .range_ (SetRange.end_ b)
  | .iter f,b => .iter f (Iter.end_ b)

abbrev args : Mode → Arena → Interval → Paths → Option Value → Slots
  | .range_ => SetRange.readArgs
  | .iter f => Iter.values f

abbrev pick : Mode → Arena → Interval → Bool → Option Value
  | .range_ => SetRange.item
  | .iter f => Iter.pick f

theorem advance (g : (endpoint mode b).Impl p q pr) (ok : Ready v x s) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args mode v x s none)) m (useful x)
      (args mode v (x.next b) out (pick mode v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  cases mode with
  | range_ => exact SetRange.next g ok
  | iter _ => exact Iter.next g ok

/-- Pair, key and value iterators and bounded set ranges share one
    history of visits to the original resident slots. -/
inductive History (mode : Mode) (v : Arena) (p : Checked) (pol : RunPolicy) (q : Bool → CheckedProc) (m : Memory) :
    Interval → Paths → List Bool → Paths → Prop where
  | nil : History mode v p pol q m x s [] s
  | step (ran : Returns p pol cost (Machine.frame (q d) (args mode v x s none)) m (useful x)
        (args mode v (x.next d) t (pick mode v x d)) m) (side : Shift.Update s t x d)
      (next_ : History mode v p pol q m (x.next d) t ds out) : History mode v p pol q m x s (d::ds) out

theorem history (q : Bool → CheckedProc) (g : ∀ b, (endpoint mode b).Impl p (q b) pr) (ok : Ready v x s) (ds : List Bool) :
    ∃ out, History mode v p pol q m x s ds out ∧ Ready v (x.consume ds) out ∧ s.Same out := by
  induction ds generalizing x s with
  | nil => exact ⟨s,.nil,ok,.refl _⟩
  | cons d ds ih =>
    obtain ⟨_,t,ran,ready,change_⟩ := advance (pol:=pol) (m:=m) (g d) ok
    obtain ⟨out,trail,h,same⟩ := ih ready
    exact ⟨out,.step ran change_ trail,h,change_.1.trans same⟩

end Shared

end ViveProofs.Libraries.BTree
