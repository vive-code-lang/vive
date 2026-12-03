-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.ConditionReads
import Vive.Compiler.Correspondence.Framed.Publications

/-! Compose the observed operand intervals into the evaluation of the
    complete written condition, with its selected continuation. -/
namespace Vive.Compiler.Correspondence.Framed.Condition

def Landed (c : Context) (whole : Tree Term) (yes no : Nat) (b : Position) : Option Bool → Prop
  | some v => b.index = if v then yes else no
  | none => ¬whole.Contains b.index ∨ ∃ ok, c.proc.code[b.pc]? = some (.ret ok)

theorem Leaf.Run.landed {l : Leaf} (run : Leaf.Run c root l a status b) : Landed c root l.yes l.no b status := by
  cases run with
  | returned _ ret => exact .inr ⟨_,ret⟩
  | exit _ _ result =>
    obtain ⟨_,_,_,loc⟩ := result
    cases status with
    | none => exact .inl loc
    | some _ => exact loc

private theorem Landed.negate (loc : Landed c root no yes b status) :
    Landed c root yes no b (status.map Bool.not) := by
  cases status with
  | none => exact loc
  | some v => cases v <;> exact loc

private theorem Landed.next {rhs : Tree Term} (loc : Landed c root (lhsYes n rhs y) (lhsNo n rhs z) b (some n)) :
    b.index = rhs.start := by cases n <;> exact loc

private theorem Landed.stop (loc : Landed c root (lhsYes n rhs y) (lhsNo n rhs z) b s) (skipped : s ≠ some n) :
    Landed c root y z b s := by
  cases s with
  | none => exact loc
  | some v => cases v <;> cases n <;> first | exact loc | exact (skipped rfl).elim

def Evaluation (c : Context) (root tree : Tree Term) (yes no : Nat) (a : Position) (v : Option Bool) (b : Position) :=
  Answers (Leaf.Run c root) (connect tree yes no) a v b ∧ c.Seen b ∧ Landed c root yes no b v

theorem Valid.evaluate {tree : Tree Term} {c : Context} {a : Position} (ok : Valid root c.program tree yes no)
    (known : c.Seen a) (at_ : a.index = tree.start)
    (tail_ : c.Rest a pc slots log) (ret : c.proc.code[pc]? = some (.ret status)) :
    ∃ v b, Evaluation c root tree yes no a v b ∧ c.Rest b pc slots log := by
  induction tree generalizing a yes no with
  | atom x =>
    obtain ⟨v,b,run,rest⟩ := Leaf.Valid.run (l := ⟨x,yes,no⟩) ok known at_ tail_ ret
    exact ⟨v,b,⟨.atom run,run.seen,run.landed⟩,rest⟩
  | negate x ih =>
    obtain ⟨v,b,⟨answer,seen,loc⟩,rest⟩ := ih ok known at_ tail_
    exact ⟨_,_,⟨.negate answer,seen,loc.negate⟩,rest⟩
  | join n lhs rhs left right =>
    obtain ⟨v,b,⟨answer,seen,loc⟩,rest⟩ := left ok.2.1 known at_ tail_
    by_cases need : v = some n
    · subst v
      obtain ⟨w,d,⟨other,known',place⟩,tail'⟩ := right ok.2.2 seen loc.next rest
      exact ⟨w,d,⟨.next answer other,known',place⟩,tail'⟩
    · exact ⟨v,b,⟨.stop answer need,seen,loc.stop need⟩,rest⟩

theorem Answers.map {label : α → β} {f : α → σ → Option Bool → σ → Prop} {g : β → σ → Option Bool → σ → Prop}
    (adapt : ∀ x s b t, f x s b t → g (label x) s b t) (run : Answers f tree a v b) :
    Answers g (tree.map label) a v b := by
  induction run with
  | atom h => exact .atom (adapt _ _ _ _ h)
  | negate _ ih => exact .negate ih
  | next _ _ left right => exact .next left right
  | stop _ skipped left => exact .stop left skipped

def Observed (c : Context) (tree : Tree Term) (expr : Surface.Expr) (a : Position) (v : Option Bool) (b : Position) :=
  ∃ leaf : Leaf, leaf.term.1 = expr ∧ Leaf.Run c tree leaf a v b

theorem Evaluation.written {r : Reading site} {c : Context}
    (eval : Evaluation c r.tree r.tree r.yes r.no a v b) :
    Answers (Observed c r.tree) (Condition.written site.term) a v b := by
  rw [←r.original,←connect_shape r.tree r.yes r.no]
  exact eval.1.map fun l _ _ _ h => ⟨l,rfl,h⟩

def Tree.All (f : α → Prop) : Tree α → Prop
  | .atom x => f x
  | .negate a => a.All f
  | .join _ a b => a.All f ∧ b.All f

theorem Valid.leaves {tree : Tree Term} (valid : Valid root p tree yes no) :
    (connect tree yes no).All (fun l => l.Valid root p) := by
  induction tree generalizing yes no with
  | atom x => exact valid
  | negate _ ih => exact ih valid
  | join _ _ _ lhs rhs => exact ⟨lhs valid.2.1,rhs valid.2.2⟩

theorem Answers.enrich (run : Answers f tree a v b) (valid : tree.All p) :
    Answers (fun x s value t => p x ∧ f x s value t) tree a v b := by
  induction run with
  | atom h => exact .atom ⟨valid,h⟩
  | negate _ ih => exact .negate (ih valid)
  | next _ _ left right => exact .next (left valid.1) (right valid.2)
  | stop _ skipped left => exact .stop (left valid.1) skipped

def Interpreted (c : Context) (root : Tree Term) (expr : Surface.Expr) (a : Position) (v : Option Bool) (b : Position) :=
  ∃ l : Leaf, l.term.1 = expr ∧ Leaf.Run c root l a v b ∧
    ∀ w answer, l.term.2.words? = some w → v = some answer →
      w.operator = relation expr ∧ ∃ test, Leaf.Inside c l a test ∧ c.Step test b ∧
        w.Truth c.program.script test.slots answer ∧ w.Original c l a test

/-- The mathematical meaning of each observed word test composes
    according to the connectives of the original expression. -/
theorem Evaluation.interpreted {r : Reading site} {c : Context} (valid : r.Correct c.program)
    (eval : Evaluation c r.tree r.tree r.yes r.no a v b) :
    Answers (Interpreted c r.tree) (Condition.written site.term) a v b := by
  rw [←r.original,←connect_shape r.tree r.yes r.no]
  apply Answers.map _ (eval.1.enrich valid.2.2.leaves)
  rintro l s status t ⟨ok,ran⟩
  exact ⟨l,rfl,ran,fun _ _ word h => Leaf.Run.original ok word (h ▸ ran)⟩

end Vive.Compiler.Correspondence.Framed.Condition

namespace Vive.Compiler.Correspondence.Framed
variable {s : Frame.Source} {ctx : Selection.Context} {graph : Core.Checked} {q : Core.CheckedProc}
  {b : Body s ctx graph q} {input : Core.Reference.Slots}

def Body.inspection (b : Body s ctx graph q) (policy : Core.RunPolicy) (width : input.size = q.decl.slots.length) :
    Condition.Context := ⟨Frame.Expansion.source b,q,policy,input,width,b.ordered,b.held⟩

/-- Each recorded conditional in the lexical reading has the written
    Boolean structure. From a concrete visit to its start followed
    by either caller return, its evaluation follows exactly the
    demanded operand paths and reaches its branch or is interrupted. -/
theorem Body.Properties.decides (props : b.Properties) (plan : readProgram s q.decl.origin = .ok p)
    (condition : site ∈ p.conditions.toList) (width : input.size = q.decl.slots.length) :
    let c := b.inspection policy width
    ∃ r : Condition.Reading site, site.read b.script = .ok r ∧ r.Correct c.program ∧
      ∀ a pc slots log ok, c.Seen a → a.index = r.tree.start → c.Rest a pc slots log → q.code[pc]? = some (.ret ok) →
        ∃ v end_, Condition.Evaluation c r.tree r.tree r.yes r.no a v end_ ∧
          Condition.Answers (Condition.Observed c r.tree) (Condition.written site.term) a v end_ ∧ c.Rest end_ pc slots log := by
  intro c
  obtain ⟨r,found,valid⟩ := props.conditions _ plan _ condition
  refine ⟨r,found,valid,?_⟩
  intro a pc slots log ok prior start rest done
  obtain ⟨v,t,eval,tail_⟩ := Condition.Valid.evaluate (c := c) valid.2.2 prior start rest done
  exact ⟨v,t,eval,eval.written,tail_⟩

end Vive.Compiler.Correspondence.Framed
