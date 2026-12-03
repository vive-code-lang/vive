-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Block

/-! Interpret structured lexical control once for both the fuelled
    evaluator and the unbounded continuation semantics. Each primitive
    describes the same region of source observations. -/
namespace Vive.Compiler.Correspondence.Lexical
abbrev Builder.{u} := {α β : Type} → Region Event α β → Type u

structure Control (M : Builder.{u}) where
  pure : {α β : Type} → (f : α → β) → M (.pure f)
  compute : {α β : Type} → (f : α → Computation β) → M (Computation.action f)
  seq : {α β γ : Type} → {a : Region Event α β} → {b : Region Event β γ} → M a → M b → M (.seq a b)
  cases : {α β γ : Type} → {a : Region Event α γ} → {b : Region Event β γ} → M a → M b → M (.cases a b)
  loop : {α β : Type} → {body : Region Event α (α ⊕ β)} → M body → M (.Repeat body)
  indexed : {ι α β : Type} → {r : ι → Region Event α β} → (∀ i, M (r i)) → M (fun (x : ι × α) => r x.1 x.2)
  blocked : {α β : Type} → M (fun (_ : α) _ (_ : β) => False)

namespace Control
variable {M : Builder.{u}} (h : Control M) {r s : Action}

def after (a : M r) (b : M s) : M (Lexical.after r s) :=
  h.seq a (h.cases b (h.pure Sum.inr))

def select (cond : Scalar) (a : M r) (b : M s) : M (Lexical.select cond r s) :=
  h.seq (h.compute (choice cond)) (h.cases (h.cases a b) (h.pure Sum.inr))

def inspect (arms : Arms) (e : Scalar) {r : Fin arms.size → Action} (cases_ : ∀ i, M (r i)) : M (arms.run e r) :=
  let one := fun (i : Fin arms.size) => h.seq (cases_ i) (h.pure (Flow.remove arms[i].names.length))
  h.seq (h.compute (arms.subject e)) (h.cases (h.indexed one) (h.pure Sum.inr))

def iteration (cond : Scalar) (b : M r) : M (Lexical.iteration cond r) :=
  h.seq (h.select cond b (h.pure (fun (s : Scope) => (.inr (.leave s) : Flow)))) (h.pure Flow.recur)

def count (name : String) (bound : Scalar) (body : M r) (rest : M s) : M (Count.run name bound r s) :=
  let pass := h.after (h.seq body (h.pure Count.finish)) (h.compute (Count.advance name))
  h.after (h.compute (Count.setup name bound))
    (h.after (h.loop (h.iteration Count.condition pass)) (h.seq (h.pure Count.exitScope) rest))

private def label (n : Nat) : (e : Option Scalar) → M (Labels.body n e)
  | some e => h.compute (Labels.segment n e)
  | none => h.blocked

def labels (first : Scalar) (steps : Array (Option Scalar)) : M (Labels.run first steps) :=
  let work := h.indexed (fun (i : Fin steps.size) => h.label steps.size steps[i])
  h.seq (h.seq (h.compute (Labels.segment steps.size first)) (h.cases (h.loop work) (h.pure id))) (h.pure _)

def block : (b : Block) → M b.run
  | .labels first steps => h.labels first steps
  | .done => h.pure Sum.inl
  | .declare n d e b => h.after (h.compute (enter true n.text d e)) (h.seq (block b) (h.pure Flow.pop))
  | .assign n d e b => h.after (h.compute (enter false n.text d e)) (block b)
  | .effect _ e b => h.after (h.compute (executeEffect e)) (block b)
  | .inspect _ e arms cases_ b => h.after (h.inspect arms e (fun i => block (cases_ i))) (block b)
  | .branch _ e y n b => h.after (h.select e (block y) (block n)) (block b)
  | .loop _ e body b => h.after (h.loop (h.iteration e (block body))) (block b)
  | .count n _ v a b => h.count n.text v (block a) (block b)
  | .transfer _ again => h.pure (fun (s : Scope) => (.inr (if again then .again s else .leave s) : Flow))
  | .ret _ v => h.compute (returnValue v)

def procedure (p : Procedure) : M p.run :=
  h.seq (h.pure (arguments p)) (h.cases (h.block p.body) (h.pure Sum.inr))

end Control

end Vive.Compiler.Correspondence.Lexical
