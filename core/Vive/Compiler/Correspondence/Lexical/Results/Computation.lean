-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Results.Range
import Vive.Compiler.Correspondence.Lexical.Propagation

/-! A declaration's response contract assigns a range to each request.
    Reason about arbitrary computations whose replies obey this contract.
    A propagated result belongs to the enclosing return domain. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Results
abbrev Replies := Request → Range

def Accepted (replies : Replies) (log : List Event) := ∀ e ∈ log, (replies e.request).accepts e.answer

theorem Accepted.append : Accepted replies (a ++ b) ↔ Accepted replies a ∧ Accepted replies b :=
  List.forall_mem_append

inductive Sound (replies : Replies) (exit : Shape) (holds : α → Prop) : Computation α → Prop where
  | done (valid : holds out) : Sound replies exit holds (.done out)
  | early (valid : exit.contains ws) : Sound replies exit holds (.early ws)
  | ask (rest : ∀ v, (replies name).accepts v → Sound replies exit holds (next v)) :
      Sound replies exit holds (.ask name args next)

namespace Sound
variable {r : Replies} {e : Shape} {p : α → Prop} {q : β → Prop} {a : Computation α} {k : α → Computation β}

theorem run (valid : Sound r e p a) (reply : Accepted r log) (seen : a.Run log out) : p out := by
  induction seen with
  | done => cases valid; assumption
  | ask _ ih =>
    cases valid with
    | ask ok =>
      obtain ⟨first,later⟩ := List.forall_mem_cons.mp reply
      exact ih (ok _ first) later

theorem bind (valid : Sound r e p a) (later : ∀ x, p x → Sound r e q (k x)) : Sound r e q (a.bind k) := by
  induction valid with
  | done h => exact later _ h
  | early h => exact .early h
  | ask _ ih => exact .ask ih

theorem handle (valid : Sound r e p a) (h : ∀ x, p x → q (f x)) (other : ∀ ws, e.contains ws → q (publish ws)) :
    Sound r e q (a.handle f publish) := by
  induction valid with
  | done ok => exact .done (h _ ok)
  | early ok => exact .done (other _ ok)
  | ask _ ih => exact .ask ih

theorem weaken {p' : α → Prop} (valid : Sound r e p a) (h : ∀ x, p x → p' x) : Sound r e p' a := by
  induction valid with
  | done ok => exact .done (h _ ok)
  | early ok => exact .early ok
  | ask _ ih => exact .ask ih

theorem thenSome {shape : Range} {m : Computation (Option α)} {next : α → Computation (Option Packet)} (valid : Sound r e test m)
    (ok : ∀ x, test (some x) → Sound r e shape.accepts (next x)) : Sound r e shape.accepts (m.thenSome next) := by
  apply valid.bind
  intro x yes
  cases x
  · exact .done trivial
  · exact ok _ yes

theorem asWord {m : Computation (Option Packet)} (valid : Sound r e test m) : Sound r e (fun _ => True) m.asWord :=
  valid.bind (fun _ _ => .done trivial)

theorem join_left {a_ b : Range} {m : Computation (Option Packet)} (valid : Sound r e a_.accepts m) : Sound r e (a_.join b).accepts m :=
  valid.weaken fun v h => by cases v; trivial; exact Range.join_left h

theorem join_right {a_ b : Range} {m : Computation (Option Packet)} (valid : Sound r e b.accepts m) : Sound r e (a_.join b).accepts m :=
  valid.weaken fun v h => by cases v; trivial; exact Range.join_right h

theorem any {v : Option Packet} : Sound r e Range.any.accepts (.done v) := .done (by cases v <;> trivial)

theorem restrict (range : Shape) (xs : Packet) :
    Sound r e (Range.shape range).accepts (.done (if range.contains xs then some xs else none)) := by
  split <;> exact .done (by first | assumption | trivial)

theorem propagate {t : Propagation} (input : t.input.contains xs) (output : t.output = e) :
    Sound r e (Range.shape t.source).accepts (t.apply xs) := by
  rcases t.cases_of_input input with ⟨v,good,_,code⟩ | ⟨err,_,_,code,good⟩ <;> rw [code]
  · exact .done good
  · exact .early (output ▸ good)

theorem launch {t : Propagation} (input : (Range.launched inferred).fits xs) (denied : e.contains (t.repack 1 0 [0])) :
    Sound r e (Range.unpacked inferred t.source).accepts (t.apply xs) := by
  rcases input with rfl | ⟨ys,rfl,ready⟩
  · exact .early denied
  · unfold Range.unpacked
    split
    · rename_i same
      have ok := ready _ same
      apply Sound.done
      change t.source.contains (ys.take t.source.width)
      rw [←Shape.size ok,List.take_length]
      exact ok
    · exact Sound.any

end Sound

end Results

end Vive.Compiler.Correspondence.Lexical
