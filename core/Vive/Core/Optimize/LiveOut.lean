-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.Optimizer

/-- May a continuation observe one of these scalar homes before replacing it?
    A result of true certifies they are all hidden. Unmodeled effects and
    exhausted search keep the original states and their checked continuation. -/
def hiddenAt (p : CheckedProc) (start : Nat) (homes : List Nat) : Bool := Id.run do
  let mask := homes.foldl (fun m i => m ||| (1 <<< i)) 0
  let mut work := [(start,mask)]
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for _ in [:2*p.code.size+1] do
    let (pc,live) :: rest := work | return true
    work := rest
    if live == 0 || seen.contains (pc,live) then continue
    seen := seen.insert (pc,live)
    let clean : Arg → Bool := fun | .lit _ => true | .reg i => !live.testBit i
    match p.code[pc]! with
    | .jump next => work := (next,live) :: work
    | .ret ok =>
      if p.decl.args.zipIdx.any (fun (s,i) => live.testBit i && p.decl.liveOnExit ok s) then return false
    | .step (.set i arg) next _ =>
      unless clean arg do return false
      work := (next,if live.testBit i then live - (1 <<< i) else live) :: work
    | .step (.cmp _ a b) yes no =>
      unless clean a && clean b do return false
      work := (yes,live) :: (no,live) :: work
    | _ => return false
  return false

end Vive.Core.Optimizer
