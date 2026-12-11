-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Services.FrameType

/-! A branch back to an earlier statement starts a labelled segment.
    At a label carry the word operands that its successors may read
    before their next assignment. A view stays bound to its formal. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)
namespace Services

private def refs : Core.IR.Arg → List Nat
  | .reg i => [i]
  | .lit _ => []

structure Uses where
  reads : List Nat := []
  writes : List Nat := []
  next : List Nat := []

private def use (find : Scripts) : Core.Op → Result Uses
  | .set i a | .countZeros _ i a => .ok {reads := refs a, writes := [i]}
  | .move i j => .ok {reads := [i],writes := [j,i]}
  | .clear i | .drop i => .ok {writes := [i]}
  | .bin _ i a b => .ok {reads := refs a ++ refs b,writes := [i]}
  | .cmp _ a b => .ok {reads := refs a ++ refs b}
  | .select _ i a b x y => .ok {reads := [a,b,x,y].flatMap refs,writes := [i]}
  | .len i _ => .ok {writes := [i]}
  | .byteLoad i _ a _ | .load i _ a => .ok {reads := refs a,writes := [i]}
  | .byteStore _ a b _ => .ok {reads := refs a ++ refs b}
  | .call name [] args ranges => do
    let sig ← find.signature name
    let windows := ranges.flatMap fun r => refs r.start ++ refs r.count
    let needed := (sig.params.words 0).map fun i => args[i]!
    return {reads := needed ++ windows,writes := args.drop sig.params.length}
  | _ => .error "unknown word dependencies"

private def uses (s : Frame.Script.Reader) (sig : FrameType) (find : Scripts) : Result (Array Uses) :=
  (Array.range s.forms.size).mapM fun pc => do
    match s.fetch pc with
    | some (.step op yes no) => return {← use find op with next := [yes,no]}
    | some (.jump dst) => return {next := [dst]}
    | some (.ret ok) => return {reads := sig.outputs ok}
    | some .fault => return {}
    | _ => throw "unknown statement"

private def prior (u : Uses) (current : Array (List Nat)) :=
  (u.reads ++ ((u.next.flatMap (fun pc => current[pc]?.getD [])).filter (!u.writes.contains ·))).eraseDups

private def solve (need : Array Uses) : Nat → Array (List Nat) → Array (List Nat)
  | 0,env => env
  | n+1,env =>
    let next := need.map (prior · env)
    if next == env then env else solve need n next

structure Header where
  pc : Nat
  live : List Nat

def headers (s : Frame.Script.Reader) (sig : FrameType) (find : Scripts) : Result (Array Header) := do
  let needs ← uses s sig find
  let back := (needs.toList.zipIdx.flatMap fun (u,pc) =>
    if s.fetch pc matches some .fault then [pc] else u.next.filter (· ≤ pc)).eraseDups
  if back.isEmpty then return #[]
  let state := solve needs needs.size (needs.map (·.reads))
  return back.toArray.map fun pc => ⟨pc,state[pc]?.getD []⟩

end Services

end Vive.Compiler.Correspondence.Lexical
