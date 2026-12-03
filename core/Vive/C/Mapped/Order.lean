-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Ranges

/-!
# Order of mapped reads

A count expression needs the valid record containing the count.
A byte interval for counted data needs the record and a representable
product. A sizeof operand names an element type without loading it.
An evaluation stops at the first rejection. Require the relevant
tests earlier in the parsed sequence before using a member or product.
-/
namespace Vive.C.Mapped

def Area.needs : Area → List Limit
  | .object p => if p.path.isEmpty then [] else [.root p.root]
  | .buffer b@(.counted d n) => [.root d.root,.root n.root,.capacity b]
  | .buffer b@(.parameter ..) => [.capacity b]
  | .bytes .. => []

private def need (s : Footprints) (r : Views.Region) := ((s.object r).map Area.needs).getD []

inductive Guard where
  | check (t : Views.Test)
  | limit (t : Limit)

def Guard.needs (s : Footprints) : Guard → List Limit
  | .limit (.capacity (.counted _ n)) => [.root n.root]
  | .limit _ => []
  | .check t => match t.check with
    | .valid a => need s a
    | .apart a b => need s a ++ need s b

def Guard.success : Guard → List Limit → List Limit
  | .limit t,ts => t::ts
  | .check _,ts => ts

def Guard.test (s : Footprints) (rt : Views.Helpers) (h : Heap) : Guard → Bool
  | .limit t => t.passes rt h
  | .check t => t.passes (s.addresses h) rt

def Guards.sequence (g : Guards) :=
  g.before.map Guard.check ++ g.limits.map Guard.limit ++ g.after_.map Guard.check

private def safe (s : Footprints) (known : List Limit) : List Guard → Bool
  | [] => true
  | t::ts => (t.needs s).all known.contains && safe s (t.success known) ts

def Guards.ordered (g : Guards) (s : Footprints) := safe s [] g.sequence

/-- A missing prerequisite is undefined. Ordinary refusal is a
defined result and stops before the next read. -/
def evaluate (s : Footprints) (rt : Views.Helpers) (h : Heap) : List Guard → Option Bool
  | [] => some true
  | t::ts =>
    if (t.needs s).all (Limit.passes rt h) then
      if t.test s rt h then evaluate s rt h ts else some false
    else none

private theorem reached (all : known.all (Limit.passes rt h)) (passed : Guard.test s rt h t) :
    (t.success known).all (Limit.passes rt h) := by
  cases t
  · exact all
  · exact Bool.and_eq_true_iff.mpr ⟨passed,all⟩

private theorem complete (plan : safe s known ts) (all : known.all (Limit.passes rt h)) :
    evaluate s rt h ts = some (ts.all (Guard.test s rt h)) := by
  induction ts generalizing known with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp plan
    have ready : (t.needs s).all (Limit.passes rt h) :=
      List.all_eq_true.mpr fun x mem => List.all_eq_true.mp all x
        (List.contains_iff_mem.mp (List.all_eq_true.mp first x mem))
    rw [evaluate,if_pos ready,List.all_cons]
    by_cases hit : t.test s rt h
    · simpa [hit] using ih tail (reached all hit)
    · simp [hit]

theorem Guards.defined (order : Guards.ordered g s) (rt : Views.Helpers) (h : Heap) :
    evaluate s rt h g.sequence = some (g.pass s rt h) := by
  have ok := complete (rt := rt) (h := h) order rfl
  simpa [sequence,pass,Views.passed,Guard.test,List.all_map,Function.comp_def,Bool.and_assoc] using ok

end Vive.C.Mapped
