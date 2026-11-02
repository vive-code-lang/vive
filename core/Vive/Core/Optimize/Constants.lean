-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.WordFacts
import Vive.Core.Optimize.Effects
import Vive.Core.Instantiation.Callees

namespace Vive.Core.Optimizer

open Vive.Analysis

private def rewrite (s : WordFacts.Facts) : Instr → Instr
  | ins@(.step op yes no) => Id.run do
    let g := WordFacts.substArg s
    let step := fun (o : Op) => (.step o yes no : Instr)
    match op with
    | .set d a => return step (.set d (g a))
    | .bin f d a b =>
      return step ((WordFacts.foldBin f (g a) (g b)).elim (.bin f d (g a) (g b)) (.set d))
    | .cmp c a b =>
      return (WordFacts.foldCmp c (g a) (g b)).elim (step (.cmp c (g a) (g b))) fun ok => .jump (if ok then yes else no)
    | .countZeros side d a =>
      if let .lit n := g a then return step (.set d (.lit (side.count n)))
      return step (.countZeros side d (g a))
    | .alloc d n => return step (.alloc d (g n))
    | .reserve d n => return step (.reserve d (g n))
    | .load d s i => return step (.load d s (g i))
    | .store s i v => return step (.store s (g i) (g v))
    | .byteLoad d s i l => return step (.byteLoad d s (g i) l)
    | .octetLoad d s i l => return step (.octetLoad d s (g i) l)
    | .byteStore s i v l => return step (.byteStore s (g i) (g v) l)
    | .bank (.save slot a) => return step (.bank (.save slot (g a)))
    | .bank (.copy dst d src i n) => return step (.bank (.copy dst (g d) src (g i) (g n)))
    | _ => return ins
  | i => i

private def transfer (inputs : InputPlan) (s : WordFacts.Facts) (op : Op) (ok : Bool) : WordFacts.Facts :=
  match op with
  | .set d (.lit n) => s.setIfInBounds d (some n)
  | .move a b => (s.setIfInBounds a none).setIfInBounds b s[a]?.join
  | .cmp .eq a b => if ok then WordFacts.onEqual s a b else s
  | _ => (writes inputs s.size op ok).foldl (fun facts i => facts.setIfInBounds i none) s

private def savedPair (code : Array Instr) : Instr → Instr
  | ins@(.step (.bank (.save s a)) next _) =>
    match code[next]? with
    | some (.step (.bank (.restore dst src)) yes _) => if s == src then .step (.set dst a) yes yes else ins
    | _ => ins
  | ins => ins

def constants (q : CheckedProc) (retained : InputPlan) : CheckedProc := Id.run do
  if q.code.isEmpty then return q
  let inputs := Array.replicate q.decl.slots.length none
  let next := fun pc s => Instr.edges (rewrite s q.code[pc]!) s (transfer retained s)
  let some reached := forward q.code.size inputs WordFacts.meet next | return q
  let code := q.code.zipWith (fun ins s => s.elim (.ret false) (rewrite · ins)) reached
  return {q with code := code.map (savedPair code)}

def prune (p : CheckedProc) : Result CheckedProc := do
  if p.code.isEmpty then return p
  let mask ← p.reachableMask
  return {p with code := p.code.zipWith (fun i live => if live then i else .ret false) mask}

end Vive.Core.Optimizer
