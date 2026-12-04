-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Callee
import Vive.C.Views.Affine.Join

/-! Align the point actions with their emitted residual rows.
    Retarget a local fallthrough to the ordinary successor. Keep
    intervening labels to count the source transitions precisely. -/
namespace Vive.C.Views.Affine
open Program (Resolver)

def ordinary : Action → Bool | .call _ => false | _ => true

def failure : Action → Option String
  | .call c => some c.no
  | .packed p => p.refusal.map (·.2)
  | .byte _ b => b.failure
  | .assign .. => none

inductive Sequence (find : Resolver) (w : Worker) : String → List Action → Type where
  | stop (l : String) : Sequence find w l []
  | jump (hit : w.fetch l = some (.jump k)) (tail : Sequence find w k xs) : Sequence find w l xs
  | row (cold : Block) (next : String) (cmd : Action) (plain : ordinary cmd)
      (hit : w.fetch l = some cold) (to_ : target cold = some next) (different : failure cmd ≠ some next)
      (tail : Sequence find w next xs) : Sequence find w l (cmd::xs)
  | invoke (next : String) (site : Call.Site) (hit : w.fetch l = some (.call {site with yes := next}))
      (different : site.no ≠ next) (child : Child find w {site with yes := next})
      (tail : Sequence find w next xs) : Sequence find w l (.call site::xs)

def Sequence.last : Sequence find w l xs → String
  | .stop k => k
  | .jump _ tail => tail.last
  | .row _ _ _ _ _ _ _ tail => tail.last
  | .invoke _ _ _ _ _ tail => tail.last

def seq? (find : Resolver) (w : Worker) (l : String) (xs : List Action) : Nat → Option (Sequence find w l xs)
  | 0 => none
  | n+1 => do
    if let some (.jump k) := w.fetch l then
      if h : w.fetch l = some (.jump k) then return .jump h (← seq? find w k xs n)
    match xs with
    | [] => return .stop l
    | a::tail =>
      let cold ← w.fetch l
      let next ← target cold
      let path ← seq? find w next tail n
      if h : ordinary a ∧ w.fetch l = some cold ∧ target cold = some next ∧ failure a ≠ some next then
        return .row cold next a h.1 h.2.1 h.2.2.1 h.2.2.2 path
      match a with
      | .call site =>
        let raw := {site with yes := next}
        if h : w.fetch l = some (.call raw) ∧ site.no ≠ next then
          return .invoke next site h.1 h.2 (← child? find w raw) path
        none
      | _ => none

structure Route (find : Resolver) (w : Worker) (p : Loop) where
  pre : Bool
  entry : String
  code : Sequence find w entry p.body

def route? (find : Resolver) (w : Worker) (p : Loop) : Option (Route find w p) := do
  let before := body? p w
  let start := before.getD p.fallback
  return ⟨before.isSome,start,← seq? find w start p.body (w.blocks.length+1)⟩

end Vive.C.Views.Affine
