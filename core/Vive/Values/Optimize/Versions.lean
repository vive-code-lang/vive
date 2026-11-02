-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Optimize.Access
import Vive.Optimize.RangeVersion

namespace Vive.Values.Optimizer

open Vive.Optimize

inductive Guard where
  | iteration (guard : LoopVersion.Guard)
  | entry (guard : RangeVersion.Guard)

structure Version where
  header : Nat
  region : LoopVersion.Region
  guard : Guard
  unchecked : Nat → Bool

private def clonable : Instr → Bool
  | .jump _ | .ret _ => true
  | .step op .. => (op matches .set .. | .countZeros .. | .bin .. | .cmp .. | .load .. | .store .. | .drop .. | .bank (.clear ..))
  | _ => false

/-- Keep each clone short. A transfer into its interior always enters the
    ordinary code; only a guard can enter the unchecked copy. -/
private def loopRegion (q : CheckedProc) (first header : Nat) : Option LoopVersion.Region := do
  let pcs := (List.range (min 16 (q.code.size - first))).map (first + ·)
  let back ← pcs.reverse.find? fun pc => (Instr.successors q.code[pc]!).contains header
  let r : LoopVersion.Region := ⟨first,back+1-first⟩
  guard ((pcs.take r.size).all fun pc => clonable q.code[pc]!)
  return r

private def version (q : CheckedProc) (base : Array Bool) (graph : Bounds.Graph) (pc : Nat)
    (iteration : Bool) : Option Version := do
  let .step (.cmp cmp a b) yes no := q.code[pc]! | none
  let slots := q.decl.slots.toArray
  let live := fun s => (q.occupied[pc]?.getD 0).testBit s
  let choose := fun (reversed : Bool) (index limit : Arg) => do
    let .reg i := index | none
    if let .reg j := limit then guard (live j)
    guard (live i && limit != index)
    let first := if iteration then (if LoopVersion.prefixArm cmp reversed then yes else no) else pc
    guard (if iteration then pc < first else !reversed && cmp == .eq && no > pc)
    let region ← loopRegion q first pc
    guard (iteration || (region.contains no && !region.contains yes))
    let pcs := (List.range region.size).map (first + ·)
    let owners := pcs.filterMap fun k => do
      guard (!base[k]?.getD false)
      let a ← Access.atInstr q.code[k]!
      guard (a.width == 1 && a.index == index && live a.owner && (slots[a.owner]?).any (·.ty == .owner))
      return a.owner
    let inside := fun k => if region.contains k then q.code[k]?.bind Access.atInstr else none
    let localGraph := region.graph graph
    if iteration then
      guard (owners.length ≥ 2)
      let g : LoopVersion.Guard := ⟨i,limit,owners.eraseDups.take 2⟩
      let facts ← Bounds.solve localGraph g.facts
      let unchecked := fun k => (inside k).any fun a => a.width == 1 &&
        (facts[k-first]?).join.any (Bounds.proves · a.owner a.index)
      guard (pcs.countP (fun k => !base[k]?.getD false && unchecked k) ≥ 2)
      return ⟨pc,region,.iteration g,unchecked⟩
    let s ← owners.head?
    let g : RangeVersion.Guard := ⟨i,limit,s⟩
    let d := g.domain
    let facts ← Cursor.solve d localGraph (g.seed d)
    let unchecked := fun k => (inside k).any fun a => a.width == 1 &&
      (facts[k-first]?).join.any (fun f => d.read f (.word a.index) (.size a.owner) == .strict)
    guard (pcs.any fun k => !base[k]?.getD false && unchecked k)
    return ⟨pc,region,.entry g,unchecked⟩
  choose false a b <|> choose true b a

def loopVersion (p : CheckedProc) (inputs : InputPlan) (base : Array Bool) : Option Version := do
  guard (p.code.size ≤ 96 && p.code.any (fun i => (Access.atInstr i).isSome))
  let heads := (List.range p.code.size).filter fun pc => p.code[pc]! matches .step (.cmp ..) ..
  guard (!heads.isEmpty)
  let graph := effects p inputs .extent
  heads.findSome? (version p base graph · true) <|> heads.findSome? (version p base graph · false)

end Vive.Values.Optimizer
