-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Rounds

open Vive Language Standard FifoGroup

private def ordered (reverse : Bool) (extra : List (Turn Event)) (branch alloc : Bool) : Policy := fun c =>
  let base := (sweep branch alloc c).turns
  { turns := extra ++ (if reverse then base.reverse else base)
    covers := ⟨branch,alloc,by
      intro path hp
      have offered : sample path branch alloc true ∈ base := List.mem_map.mpr ⟨_,hp,rfl⟩
      cases reverse <;> simp_all⟩ }

private inductive Mode where
  | forward | backward | alternate | delayed | errors

private def Mode.name : Mode → String
  | .forward => "forward" | .backward => "reverse" | .alternate => "alternating"
  | .delayed => "32 extra polls" | .errors => "injected errors"

private def firstReturn (p : Image Op Cut) (c : Config) : List (Turn Event) → Option Nat
  | [] => if c.1.result?.isSome then some 0 else none
  | t :: rest => if c.1.result?.isSome then some 0 else do
    let d ← tick p c t
    return (← firstReturn p d rest) + 1

private def schedule (n : Nat) (mode : Mode) : List Policy :=
  (List.range n).map fun i => match mode with
    | .forward => sweep true true
    | .backward => ordered true [] false false
    | .alternate => ordered (i % 2 == 0) [] (i % 3 == 0) (i % 2 == 0)
    | .delayed => ordered true (List.replicate 32 (sample [false] true true true)) true true
    | .errors => ordered false [sample [true] true true false,sample [false] true true false] true true

private def exercise (name source : String) (n : Nat) (expected : Bool) (mode : Mode) :
    IO Unit := do
  let p ← IO.ofExcept (LowLevel.compile source)
  let e ← IO.ofExcept (LowLevel.checkExecutable p)
  let c := initial e 19
  let policies := schedule n mode
  let some (z,turns) := drive p.image c policies | throw (IO.userError "round execution failed")
  let some (replay,changes) := countRun p.image c turns | throw (IO.userError "trace failed to replay")
  unless replay == z do throw (IO.userError "trace reached a different machine or store")
  let expectedVerdict := match check p e n with
    | .admitted => expected | .stranded _ => !expected | .inconclusive => false
  unless expectedVerdict do throw (IO.userError "unexpected source admission")
  let status := z.1.result?.map Prod.fst
  if expected then
    let want := match mode with | .errors => false | _ => true
    unless status == some want do throw (IO.userError s!"unexpected return: {status}")
  else
    unless parked p.image z do throw (IO.userError "stranded control did not reach a FIFO wait")
  let first := firstReturn p.image c turns
  unless first.isSome == status.isSome do throw (IO.userError "return prefix disagrees with result")
  let firstText := first.elim "-" toString
  let statusText := status.elim "unfinished" (fun ok => if ok then "ok" else "err")
  IO.println s!"{name}\t{mode.name}\t{n}\t{turns.length}\t{firstText}\t{changes}\t{statusText}"

def main : IO Unit := do
  IO.println "program\tpolicy\tround bound\tturns\tfirst returned turn\tchanges\tresult"
  for (name,source,n) in [
    ("stream",include_str "../../../bench/native/channel-stream.vive",14),
    ("nested",include_str "nested-stream.vive",22)] do
    for mode in [Mode.forward,.backward,.alternate,.delayed,.errors] do
      exercise name source n true mode
  exercise "stranded" (include_str "stranded-join.vive") 22 false .backward
