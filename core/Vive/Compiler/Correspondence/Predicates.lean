-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Terms
import Vive.Compiler.Correspondence.Observations

/-! Compare the relation known on each emitted edge with the original
    word predicate, allowing either operand order or branch polarity. -/
namespace Vive.Compiler.Correspondence.Frame.Predicate
open Core Reference Order
open IR (WordRelation)
open Lexical (opposite opposite_iff wordOrder? wordOrder_value)

def relation (p : Predicate) : Option WordRelation := do
  let r ← match p.operator with
    | "==" => some WordRelation.equal | "!=" => some .different
    | "<" => some .less | "<=" => some .atMost | ">" => some .greater | ">=" => some .atLeast
    | _ => none
  return if p.negate then opposite r else r

abbrev Accept (p : Predicate) (edge : WordRelation) (dst : Nat) : Prop :=
  (p.relation = some edge ∧ dst = Frame.destination p.alternatives true) ∨
    (p.relation = some (opposite edge) ∧ dst = Frame.destination p.alternatives false)

abbrev Pair (p : Predicate) (cmp : IR.Cmp) (a b : Arg) (y n : Nat) :=
  (a = p.left ∧ b = p.right ∧ p.Accept (cmp.edge true) y ∧ p.Accept (cmp.edge false) n) ∨
  (a = p.right ∧ b = p.left ∧ p.Accept (cmp.edge true).flip y ∧ p.Accept (cmp.edge false).flip n)

def Valid (p : Predicate) (s : Order.Program) : Prop :=
  match s.read p.site with
  | some (.step (.scalar d (.integer op a b)) _ _) =>
    p.destination = some d ∧ ∃ c ∈ wordOrder? op, p.Pair c a b 1 0
  | some (.step (.cmp cmp a b) y n) => p.destination = none ∧ p.Pair cmp a b y n
  | some (.step (.select cmp d a b (.lit y) (.lit n)) _ _) =>
    p.destination = some d ∧ p.Pair cmp a b y.toNat n.toNat
  | _ => False

instance : Decidable (Valid p s) := by unfold Valid; split <;> infer_instance

def certify (s : Order.Program) : Result (PLift (∀ p ∈ s.script.predicates, p.Valid s)) :=
  if h : ∀ p ∈ s.script.predicates, p.Valid s then .ok ⟨h⟩
  else .error "comparison operands or successor disagree with the source predicate"

def Decides (p : Predicate) (get : Arg → Result UInt64) (dst : Nat) :=
  ∃ a b r, get p.left = .ok a ∧ get p.right = .ok b ∧ p.relation = some r ∧
    ((r.holds a.toNat b.toNat ∧ dst = Frame.destination p.alternatives true) ∨ (¬ r.holds a.toNat b.toNat ∧ dst = Frame.destination p.alternatives false))

private theorem accepted {get : Arg → Result UInt64} {r : WordRelation} (found : r.holds x.toNat y.toNat)
    (left : get p.left = .ok x) (right : get p.right = .ok y)
    (edge : Accept p r dst) : Decides p get dst := by
  rcases edge with ⟨e,y⟩|⟨e,n⟩
  · exact ⟨_,_,_,left,right,e,.inl ⟨found,y⟩⟩
  · exact ⟨_,_,_,left,right,e,.inr ⟨fun h => (opposite_iff ..).mp h found,n⟩⟩

theorem Pair.outcome {get : Arg → Result UInt64} (h : Pair p cmp a b y n)
    (left : get a = .ok x) (right : get b = .ok v) :
    p.Decides get (if cmp.eval x v then y else n) := by
  have result := cmp.edge_sound x v
  rcases h with ⟨rfl,rfl,pass,fail⟩|⟨rfl,rfl,pass,fail⟩
  · apply accepted result left right
    cases bit : cmp.eval x v <;> simp [bit] <;> assumption
  · apply accepted (WordRelation.flip_sound result) right left
    cases bit : cmp.eval x v <;> simp [bit] <;> assumption

def Outcome (p : Predicate) (s : Order.Program) (slots : Slots) (dst : Nat) (out : Reference.Effect) :=
  -- Use exactly the operand read of the certified source operation.
  let get := match s.read p.site with
    | some (.step (.scalar _ (.integer ..)) _ _) => readInteger slots
    | _ => readArg slots
  match p.destination with
  | none => p.Decides get dst ∧ out.slots = slots
  | some result =>
    ∃ w : UInt64, p.Decides get w.toNat ∧ out.ok = true ∧ out.slots = slots.set! result (some (.word w))

theorem Valid.run (predicate : Valid p s) (entry : s.read p.site = some (.step op y n))
    (ran : runOp policy slots m op = .ok out) :
    p.Outcome s slots (if out.ok then y else n) out ∧ out.mem = m := by
  unfold Valid at predicate
  split at predicate <;> try contradiction
  all_goals
    rename_i ins
    simp only [entry,Option.some.injEq,IR.Instruction.step.injEq] at ins
    obtain ⟨rfl,rfl,rfl⟩ := ins
    obtain ⟨dest,pair⟩ := predicate
    simp only [Outcome,dest,entry]
  · obtain ⟨cmp,c,rel⟩ := pair
    obtain ⟨value,got,effect⟩ := Result.bind_ok ran
    obtain ⟨x,left,rest⟩ := Result.bind_ok got
    obtain ⟨v,right,eq⟩ := Result.bind_ok rest
    have truth := Pair.outcome rel left right
    obtain ⟨dst,valueEq⟩ := wordOrder_value c x v
    simp only [valueEq, Option.map_some, dst] at eq
    cases eq
    cases effect
    refine ⟨⟨_,?_,rfl,rfl⟩,rfl⟩
    split at truth <;> simp [*]
  all_goals
    obtain ⟨x,left,rest⟩ := Result.bind_ok ran
    obtain ⟨v,right,eq⟩ := Result.bind_ok rest
    have truth := pair.outcome left right
  · cases eq
    exact ⟨⟨truth,rfl⟩,rfl⟩
  · obtain ⟨value,choice,effect⟩ := Result.bind_ok eq
    cases effect
    refine ⟨⟨value,?_,rfl,rfl⟩,rfl⟩
    split at choice <;> cases choice <;> simpa only [*,↓reduceIte] using truth

/-- A comparison in the real graph takes the lexical successor or
    publishes the selected literal according to the unsigned relation. -/
theorem Valid.branch (predicate : Valid p s) (ordered : Order.Valid s q)
    (site : Reached s q p.site pc) (arity : start.size = q.decl.slots.length)
    (prior : Actual s.graph q policy start pc slots log)
    (target : q.code[pc]? = some (.step op y n)) (test : transfer s.script op = false)
    (ran : runOp policy slots m op = .ok out) :
    ∃ j, Reached s q j (if out.ok then y else n) ∧
      p.Outcome s slots j out ∧ out.mem = m := by
  obtain ⟨_,rel,edges⟩ := ordered _ _ site
  cases rel with
  | halt _ b | fault _ b | jump _ b | insertedJump b => simp [target] at b
  | action a b same _ =>
    simp only [target,Option.some.injEq,IR.Instruction.step.injEq] at b
    obtain ⟨rfl,rfl,rfl⟩ := b
    have source := Homes.same_effect same (Homes.knowledge arity prior.visit) ran
    have next := edges _ (path_mem (Alignment.refused ran))
    refine ⟨_,?_,predicate.run a source⟩
    cases bit : out.ok <;> simpa [bit] using next
  | rearrange b aux =>
    simp only [target,Option.some.injEq,IR.Instruction.step.injEq] at b
    obtain ⟨rfl,_,_⟩ := b
    simp [allowed,test] at aux

end Vive.Compiler.Correspondence.Frame.Predicate
