-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.WholeSyntax

/-! When the guard shares its label with the scalar test, copy the cycle for
    proving the memmove. The direct edge retains the actual C
    labels, including their backedge to the guarded preheader. -/
namespace Vive.C.Views.Relocate

open Counted (Statement)
namespace Whole

private def copied : Statement → Option (String × Statement)
  | .assign x v l => some (l,.assign x v (label l))
  | .byte g s => some (s.success,.byte g {s with success := label s.success})
  | .jump l => some (l,.jump (label l))
  | _ => none

private def cycle (get : String → Option Statement) (head : String) : Nat → String → List (String × Statement)
  | 0,_ => []
  | k+1,l =>
    if l = head then [] else
      match (get l).bind copied with
      | some (next,b) => (label l,b) :: cycle get head k next
      | none => []

def entries (p : Whole) (get : String → Option Statement) (fuel : Nat) :=
  if p.labeledFallback then [] else
  let first := p.countdown.branch p.laps p.exit
  (p.direct,first p.body) :: (p.project.fallback,first p.project.body) :: cycle get p.fallback fuel p.body

end Whole

end Vive.C.Views.Relocate
