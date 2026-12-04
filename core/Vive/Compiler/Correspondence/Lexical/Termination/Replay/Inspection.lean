-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Script

/-! At each lexical loop the recurrent state consists of a scope and,
    for a labelled region, an index. Record its decidable equality
    alongside the existing control interpretation. This permits
    detection of a repeated state during pure reduction. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
namespace Replay
inductive Inspectable : {α : Type} → Code ι α → Type 1 where
  | done : Inspectable (.done x)
  | blocked : Inspectable .blocked
  | request (tail : ∀ x, Inspectable (rest x)) : Inspectable (.request env req args rest)
  | seq (entry : Inspectable c) (tail : ∀ x, Inspectable (rest x)) : Inspectable (.seq c rest)
  | loop {body : α → Code ι (α ⊕ β)} (same : DecidableEq α) (step : ∀ x, Inspectable (body x)) : Inspectable (.loop body y)

private def computation (env : ι) : (m : Computation α) → Inspectable (Code.compute env m)
  | .done _ => .done
  | .early _ => .blocked
  | .ask _ _ next => .request (fun x => computation env (next x))

private abbrev Plain {r : Region Event α β} (p : Plan ι r) : Type 1 := (env : ι) → (x : α) → Inspectable (p.code env x)

private def value (f : α → β) : Plain (ι := ι) (Plan.pure f) := fun _ _ => .done
private def yields (f : α → Computation β) : Plain (ι := ι) (Plan.compute f) := fun env x => computation env (f x)
private def seq (a : Plain p) (b : Plain q) : Plain (Plan.seq p q) := fun env x => .seq (a env x) (b env)
private def cases_ (a : Plain p) (b : Plain q) : Plain (Plan.cases p q) := fun env x => match x with
  | .inl v => a env v
  | .inr v => b env v

private def loop {r : Region Event α (α ⊕ β)} {p : Plan ι r} [DecidableEq α] (a : Plain p) : Plain (Plan.loop p) :=
  fun env _ => .loop inferInstance (a env)

private def indexed {f : σ → Region Event α β} {r : ∀ i, Plan ι (f i)}
    (part : ∀ i, Plain (r i)) : Plain (Plan.indexed r) :=
  fun env (i,x) => part i env x

section
variable {x y : Action} {r : Plan ι x} {s : Plan ι y}

private def after (a : Plain r) (b : Plain s) : Plain ((control ι).after r s) :=
  seq a (cases_ b (value _))

private def select (e : Scalar) (a : Plain r) (b : Plain s) : Plain ((control ι).select e r s) :=
  seq (yields _) (cases_ (cases_ a b) (value _))

private def inspect (xs : Arms) (e : Scalar) {body : Fin xs.size → Action} {r : ∀ i, Plan ι (body i)}
    (each : ∀ i, Plain (r i)) : Plain ((control ι).inspect xs e r) :=
  seq (yields _) (cases_ (indexed (fun i => seq (each i) (value (Flow.remove xs[i].names.length)))) (value _))

private def iteration (e : Scalar) (body : Plain r) : Plain ((control ι).iteration e r) :=
  seq (select e body (value _)) (value _)

private def count (n : String) (e : Scalar) (a : Plain r) (b : Plain s) : Plain ((control ι).count n e r s) :=
  after (yields _) (after (loop (iteration _ (after (seq a (value _)) (yields _)))) (seq (value _) b))

end

private def label (n : Nat) : (e : Option Scalar) → Plain ((control ι).label n e)
  | none => fun _ _ => .blocked
  | some _ => yields _

private def labels (first : Scalar) (steps : Array (Option Scalar)) : Plain ((control ι).labels first steps) :=
  seq (seq (yields _) (cases_ (loop (indexed (fun (i : Fin steps.size) => label steps.size steps[i]))) (value _))) (value _)

private def block : (b : Block) → Plain ((control ι).block b)
  | .labels first steps => labels first steps
  | .done => value _
  | .declare _ _ _ b => after (yields _) (seq (block b) (value _))
  | .assign _ _ _ b => after (yields _) (block b)
  | .effect _ _ b => after (yields _) (block b)
  | .inspect _ e arms cases_ b => after (inspect arms e (fun i => block (cases_ i))) (block b)
  | .branch _ e y n b => after (select e (block y) (block n)) (block b)
  | .loop _ e body b => after (loop (iteration e (block body))) (block b)
  | .count n _ v a b => count n.text v (block a) (block b)
  | .transfer _ _ => value _
  | .ret _ _ => yields _

private def publish : (a : Flow) → Inspectable (ι := ι) (SmallStep.publish a)
  | .inr (.answer _) => .done
  | .inl _ | .inr (.leave _) | .inr (.again _) => .blocked

def invoke (env : ι) (p : Procedure) (args : Packet) : Inspectable (SmallStep.invoke env p args) :=
  let part : Plain ((control ι).procedure p) := seq (value _) (cases_ (block p.body) (value _))
  .seq (part env args) publish

end Replay

end Termination

end Vive.Compiler.Correspondence.Lexical
