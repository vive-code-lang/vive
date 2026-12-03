-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Operators
import Vive.Compiler.Correspondence.Lexical.Rows

/-! Symbolic replay evaluates a computation up to its next request.
    The recorded occurrence can be resumed with any reply. Intrinsic
    evidence relates every recognized view to the concrete evaluator. -/
namespace Vive.Compiler.Correspondence.Lexical
abbrev Replies := List (Option Terms)
abbrev Replies.values (v : Inputs) (xs : Replies) := xs.map (Option.map (Terms.eval v))

abbrev Interpret (α β : Type) := Inputs → α → β

abbrev Shown (i : Interpret α β) (f : Facts) (c : Inputs → Computation β) (rs : Replies) :=
  {x : View Term α // Fact f fun v => (c v).replay (rs.values v) = x.map (Term.eval v) (i v)}

abbrev optional (i : Interpret α β) : Interpret (Option α) (Option β) := fun v => Option.map (i v)
abbrev many (i : Interpret α β) : Interpret (List α) (List β) := fun v => List.map (i v)

namespace Shown

def finish {i : Interpret α β} {x : Inputs → β} (t : α) (eq : Fact f fun v => x v = i v t) :
    Shown i f (fun v => .done (x v)) rs :=
  ⟨.done t rs,fun v h => by simp [eq v h, View.map]⟩

def word {x : Inputs → Option UInt64} (w : Symbolic f x) :
    Shown (optional Term.eval) f (fun v => .done (x v)) rs :=
  finish w.val w.property

def bind? {i : Interpret α β} {j : Interpret γ δ} {a : Inputs → Computation β}
    {k : Inputs → β → Computation δ} (first : Option (Shown i f a rs))
    (next : (t : α) → (rest : Replies) → Option (Shown j f (fun v => k v (i v t)) rest)) :
    Option (Shown j f (fun v => (a v).bind (k v)) rs) := do
  match ← first with
  | ⟨.early ws,eq⟩ =>
    return ⟨.early ws,fun v h => by simp [Computation.replay_bind,eq v h,View.map,View.andThen]⟩
  | ⟨.pending n args,eq⟩ =>
    return ⟨.pending n args,fun v h => by simp [Computation.replay_bind,eq v h,View.map,View.andThen]⟩
  | ⟨.done w replies,eq⟩ =>
    let ⟨y,hr⟩ ← next w replies
    return ⟨y,fun v h => by simpa [Computation.replay_bind,eq v h,View.map,View.andThen] using hr v h⟩

def thenSome? {i : Interpret α β} {j : Interpret γ δ} {a : Inputs → Computation (Option β)}
    {k : Inputs → β → Computation (Option δ)} (first : Option (Shown (optional i) f a rs))
    (next : (t : α) → (rest : Replies) → Option (Shown (optional j) f (fun v => k v (i v t)) rest)) :
    Option (Shown (optional j) f (fun v => (a v).thenSome (k v)) rs) :=
  bind? (k := fun v w => w.elim (.done none) (k v)) first fun x rest =>
    match x with
    | none => some (finish none fun _ _ => rfl)
    | some w => next w rest

def atom {x : Inputs → Option UInt64} (w : Symbolic f x) :
    Shown (optional Terms.eval) f (fun v => .done (Packet.atom (x v))) rs :=
  finish (Packet.atom w.val) fun v h => by dsimp only; rw [w.property v h]; cases w.val <;> rfl

abbrev Value := Shown (optional Terms.eval)

def asWord? {a : Inputs → Computation (Option Packet)} (m : Option (Value f a rs)) :
    Option (Shown (optional Term.eval) f (fun v => (a v).asWord) rs) :=
  bind? (k := fun _ x => .done (x.bind Packet.one)) m fun t _ =>
    some (finish (t.bind Packet.one) fun v _ => by cases t <;> simp [optional])

def ask (name : Request) (args : List Term) (rs : Replies) :
    Shown (optional Terms.eval) f (fun v => .ask name (args.map (Term.eval v)) .done) rs :=
  match rs with
  | [] => ⟨.pending name args,fun _ _ => rfl⟩
  | r::rest => ⟨.done r rest,fun _ _ => by simp [Computation.replay,View.map]⟩

end Shown

end Vive.Compiler.Correspondence.Lexical
