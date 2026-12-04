-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.LoanLiveness
import ViveProofs.Diagnostics.Sites.Projection

/-! An inserted loan-release chain contains one end for the
    selected locals and any required descriptor returns. All
    of its instructions carry the source location of the edge. -/
namespace ViveProofs.Diagnostics.Sites.Loans
open Vive.Core Check.LoanLiveness

/-- The positions live after the operation but dead at its successor. -/
def ended (p : Plan) (pc dest : Nat) (e : Edge) :=
  let except := fun (bits mask : Nat) => bits ^^^ (bits &&& mask)
  p.mask &&& except (except p.live[pc]! e.written ||| e.live) p.live[dest]!

def endLine (p : Plan) (site : String) (loans : List Nat) : Line :=
  {location := site, content := "end loans" :: loans.map (p.slots[·]!.name)}

def returnLine (p : Plan) (site : String) (i root : Nat) : Line :=
  let op := restore i root p.slots[root]!.ty p.slots[i]!.ty
  {location := site, content := [restoreName op,p.slots[i]!.name,p.slots[root]!.name]}

def returned (p : Plan) (site : String) (i : Nat) : Option Row :=
  p.lenders[i]?.map fun root => (.step (restore i root p.slots[root]!.ty p.slots[i]!.ty) 0 0,returnLine p site i root)

def releases (p : Plan) (site : String) (mask : Nat) : List Row :=
  if mask == 0 then [] else
    let loans := p.locals.filter (mask.testBit ·)
    (.step (.endLoans loans) 0 0,endLine p site loans) ::
      if p.lenders.isEmpty then [] else loans.filterMap (returned p site)

private theorem folded {f : (Nat × Body) → Nat → (Nat × Body)} (read_ : Nat → Option Row)
    (xs : List Nat) (a : Nat × Body) (aligned : a.2.1.size = a.2.2.size)
    (each : ∀ s i, s.2.1.size = s.2.2.size → Added s.2 (f s i).2 (read_ i).toList) :
    Added a.2 (xs.foldl f a).2 (xs.filterMap read_) := by
  induction xs generalizing a with
  | nil => exact .refl aligned
  | cons x xs ih =>
    have step := each a x aligned
    have done := step.then_ (ih _ step.1)
    rw [List.foldl_cons,List.filterMap_cons]
    cases hit : read_ x <;> simpa [hit] using done

private theorem step {s : Nat × Body} (p : Plan) (site : String) (i : Nat)
    (aligned : s.2.1.size = s.2.2.size) :
    let (pc,ops,ls) := s
    let next : Nat × Body := match p.lenders[i]? with
      | none => (pc,ops,ls)
      | some root => (ops.size,ops.push (.step (restore i root p.slots[root]!.ty p.slots[i]!.ty) pc pc),
                     ls.push (returnLine p site i root))
    Added s.2 next.2 (returned p site i).toList := by
  obtain ⟨start,ops,ls⟩ := s
  dsimp only [returned]
  cases p.lenders[i]?
  · exact .refl aligned
  · exact pushed (a := (ops,ls)) aligned _ _

theorem edge {ops : Array Instr} {ls : Array Line} (p : Plan) (d : Proc) (pc dst : Nat) (e : Edge)
    (aligned : ops.size = ls.size) :
    Added (ops,ls) (p.edge d pc dst e ops ls).2 (releases p d.body[pc]!.location (ended p pc dst e)) := by
  let site := d.body[pc]!.location
  let mask := ended p pc dst e
  let loans := p.locals.filter (mask.testBit ·)
  have first := pushed (a := (ops,ls)) aligned (.step (.endLoans loans) dst dst) (endLine p site loans)
  unfold Plan.edge releases
  dsimp only
  split
  · rename_i absent
    have empty : (ended p pc dst e == 0) = true := absent
    rw [if_pos empty]
    exact .refl aligned
  rename_i present
  have need : ¬(ended p pc dst e == 0) = true := present
  rw [if_neg need]
  split
  · exact first
  · apply first.then_
    apply folded (returned p site) _ _ first.1
    exact fun s i h => step p site i h

end ViveProofs.Diagnostics.Sites.Loans
