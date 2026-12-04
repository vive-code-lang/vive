-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Results.Region

/-! A local assignment checks its declared shape and updates the nearest
    binding. Branches and iterations preserve their surrounding
    context. A return or a propagated error leaves the procedure with
    its declared packet shape. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Results
namespace Expression
variable {d : Shape} {t : Scalar} (e : Expression r d ctx t)
include e

theorem declare : Start r d ctx ((.named name,.shape ty)::ctx) (Computation.action (Lexical.enter true name ty t)) := by
  apply handles (fun x ok => (e.run x ok).thenSome (fun val _ => Sound.restrict ty val))
  intro _ v ready h
  cases v
  · trivial
  · exact Ready.cons h ready

theorem assign (dcl : (ctx.kind (.named n)).acceptsType ty) : Valid r d ctx (Computation.action (Lexical.enter false n ty t)) := by
  apply handles (fun x ok => (e.run x ok).thenSome (fun val _ => Sound.restrict ty val))
  intro _ v ready h
  cases v
  · trivial
  · exact ready.assign (Range.fits_type dcl h)

theorem effect : Valid r d ctx (Computation.action (executeEffect t)) := by
  apply handles e.run
  intro _ v ready _
  cases v
  · trivial
  · exact ready

theorem inspect (arms : Arms) :
    Hoare r (Ready ctx) (Either (introduced arms ctx e.range) (Ending d ctx)) (Computation.action (arms.subject t)) :=
  handles e.run arms.route (fun x v ok h => route arms x ok v h)

theorem returns (fit : e.range.within d) : Valid r d ctx (Computation.action (returnValue (some t))) := by
  apply handles e.run
  intro _ v _ h
  cases v
  · trivial
  · exact Range.contains h fit

theorem condition : Hoare r (Ready ctx) (Either (Either (Ready ctx) (Ready ctx)) (Ending d ctx))
    (Computation.action (choice t)) := by
  apply handles (fun x ok => (e.run x ok).asWord)
  intro _ v ready _
  cases v
  · trivial
  · simp only [decideBranch]
    split <;> exact ready

theorem bound : Start r d ctx (Context.count name ctx) (Computation.action (Count.setup name t)) := by
  apply handles (fun x ok => (e.run x ok).asWord)
  intro _ v ready _
  cases v
  · trivial
  · exact Ready.cons trivial (.cons trivial (.cons trivial ready))

end Expression

namespace Valid
variable {d : Shape} {ctx : Context} {r : Replies} {cond : Scalar} {a b : Action}

theorem nop : Valid r d ctx Block.done.run := Hoare.pure (fun _ h => h)

theorem refuse : Valid r d ctx (Computation.action (returnValue none)) := by
  constructor
  intro v _ _ _ out _
  cases out
  trivial

theorem transfer (s : Vive.Surface.Site) (again : Bool) : Valid r d ctx (Block.transfer s again).run := by
  apply Hoare.pure
  intro _ ok
  cases again <;> exact ok

theorem select (c : Expression r d ctx cond) (y : Valid r d ctx a) (n : Valid r d ctx b) :
    Valid r d ctx (Lexical.select cond a b) :=
  c.condition.andThen (y.cases n)

theorem loop (c : Expression r d ctx cond) (body : Valid r d ctx a) :
    Hoare r (Ready ctx) (Either (Ready ctx) (Ending d outer)) (.Repeat (iteration cond a)) := by
  have leave : Valid r d ctx (.pure (fun s => .inr (.leave s))) := Hoare.pure (fun _ ok => ok)
  exact Hoare.loop ((select c body leave).map Flow.recur (fun _ => Fits.recur))

theorem branches {arms : Arms} {bodies : Fin arms.size → Action} (c : Expression r d ctx cond)
    (all : ∀ i, Valid r d (locals arms ctx c.range i) (bodies i)) : Valid r d ctx (arms.run cond bodies) := by
  apply (c.inspect arms).andThen
  have handler (i : Fin arms.size) : Hoare r (Ready (locals arms ctx c.range i)) (Fits d ctx) (arms.handler bodies i) := by
    apply (all i).map (Flow.remove _)
    intro v ok
    have dropped := Fits.remove (extra := Context.fields arms[i].names c.range) ok
    simpa [Context.fields] using dropped
  constructor
  intro x _ _ start seen good
  exact (handler x.1).get start seen good

private theorem advance (cert : Expression r d (Context.count n ctx) Count.increment) :
    Valid r d (Context.count n ctx) (Computation.action (Count.advance n)) := by
  apply handles (fun x ok => (cert.run x ok).asWord)
  intro _ v ready _
  cases v
  · trivial
  · apply Ready.assign
    · exact ready.assign (by simp [Context.count,Context.kind,Range.fits])
    · have disjoint : Binding.cursor ≠ .named n := by simp
      simp [Context.count,Context.kind,List.lookup,beq_eq_false_iff_ne.mpr disjoint,Range.fits]

theorem count (c : Expression r d ctx cond) (test : Expression r d (Context.count name ctx) Count.condition)
    (inc : Expression r d (Context.count name ctx) Count.increment) (body : Valid r d (Context.count name ctx) a)
    (after_ : Valid r d ctx b) : Valid r d ctx (Count.run name cond a b) := by
  have pass : Valid r d (Context.count name ctx) (Count.pass name a) :=
    Hoare.andThen (body.map Count.finish (fun _ => Fits.finish)) (advance inc)
  have close : Hoare r (Ready (Context.count name ctx)) (Ready ctx) (.pure Count.exitScope) :=
    Hoare.pure (fun _ h => Ready.drop (extra := Context.count name []) h)
  exact c.bound.andThen ((loop test pass).andThen (close.seq after_))

end Valid

end Results

end Vive.Compiler.Correspondence.Lexical
