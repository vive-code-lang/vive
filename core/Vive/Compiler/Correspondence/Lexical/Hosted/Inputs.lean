-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Vacancies

/-! Gather each actual from its original physical place. A live formal
    supplies the predicted word and an output formal starts vacant. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace HostFrame

private def field (role : WordRole) (x : UInt64) := if role.entry then some (Value.word x) else none

private def ready (s : State) (role : WordRole) (t : Term) (src : Nat) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width → slots[src]! = field role (t.eval v))) := do
  if live : role.entry then
    match eq : s.bank src with
    | .word w =>
      let same ← s.same w t
      return ⟨fun {v} _ _ ok => by
        have here := ok.bank src
        simp only [eq,Cell.holds,same.down _ ok.facts] at here
        simp [field,live,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,here]⟩
    | _ => throw s!"expected a word in host argument slot {src}"
  else
    let vacant ← vacancy s src
    return ⟨fun ok => by simp [field,live,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,vacant.down ok]⟩

structure Prepared (s : State) (roles : List WordRole) (xs : List Nat) (terms : Terms) : Prop where
  places : xs.length = roles.length
  values : terms.length = roles.length
  frame : ∀ {v slots width}, s.Valid v slots width → xs.map (slots[·]!) = roles.zipWith field (terms.eval v)

def prepare (s : State) : (roles : List WordRole) → (xs : List Nat) → (ts : Terms) → Result (PLift (Prepared s roles xs ts))
  | [],[],[] => .ok ⟨⟨rfl,rfl,fun _ => rfl⟩⟩
  | r::rs,i::xs,t::ts => do
    let head ← ready s r t i
    let tail ← prepare s rs xs ts
    return ⟨⟨congrArg Nat.succ tail.down.places,congrArg Nat.succ tail.down.values,
      fun valid => by simp only [Terms.eval,List.map_cons,List.zipWith_cons_cons,List.cons.injEq]; exact ⟨head.down valid,tail.down.frame valid⟩⟩⟩
  | _,_,_ => .error "incorrect number of host arguments"

theorem Prepared.gather (f : Prepared s rs xs ts) (h : State.Valid s v slots width) :
    prepareCall slots xs [] = .ok (some (initial rs (ts.eval v),[])) := by
  change Except.ok (some ((xs.map (slots[·]!)).toArray,[])) = Except.ok (some (initial rs (ts.eval v),[]))
  rw [f.frame h]
  rfl

end HostFrame

end Vive.Compiler.Correspondence.Lexical
