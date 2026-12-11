-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison.Proof
import Vive.Compiler.Correspondence.Observations
import Vive.Core.IR.Comparison

/-! Compare the relation known on each emitted edge with the original
    word predicate, allowing either operand order or branch polarity. -/
namespace Vive.Compiler.Correspondence.Frame.Predicate
open Core Reference Order
open IR (WordRelation)

def complement : WordRelation → WordRelation
  | .equal => .different | .different => .equal
  | .less => .atLeast | .atLeast => .less
  | .greater => .atMost | .atMost => .greater

private theorem opposite {r : WordRelation} (h : r.holds x y) : ¬ (complement r).holds x y := by
  cases r <;> simp_all [complement,WordRelation.holds] <;> omega

def relation (p : Predicate) : Option WordRelation := do
  let r ← match p.operator with
    | "==" => some WordRelation.equal | "!=" => some .different
    | "<" => some .less | "<=" => some .atMost | ">" => some .greater | ">=" => some .atLeast
    | _ => none
  return if p.negate then complement r else r

abbrev Accept (p : Predicate) (edge : WordRelation) (dst : Nat) : Prop :=
  (p.relation = some edge ∧ dst = Frame.destination p.alternatives true) ∨
    (p.relation = some (complement edge) ∧ dst = Frame.destination p.alternatives false)

abbrev Pair (p : Predicate) (cmp : IR.Cmp) (a b : Arg) (y n : Nat) :=
  (a = p.left ∧ b = p.right ∧ p.Accept (cmp.edge true) y ∧ p.Accept (cmp.edge false) n) ∨
  (a = p.right ∧ b = p.left ∧ p.Accept (cmp.edge true).flip y ∧ p.Accept (cmp.edge false).flip n)

def Valid (p : Predicate) (s : Order.Program) : Prop :=
  match s.read p.site with
  | some (.step (.cmp cmp a b) y n) => p.destination = none ∧ p.Pair cmp a b y n
  | some (.step (.select cmp d a b (.lit y) (.lit n)) _ _) =>
    p.destination = some d ∧ p.Pair cmp a b y.toNat n.toNat
  | _ => False

instance : Decidable (Valid p s) := by unfold Valid; split <;> infer_instance

def certify (s : Order.Program) : Result (PLift (∀ p ∈ s.script.predicates, p.Valid s)) :=
  if h : ∀ p ∈ s.script.predicates, p.Valid s then .ok ⟨h⟩
  else .error "comparison operands or successor disagree with the source predicate"

def Decides (p : Predicate) (slots : Slots) (dst : Nat) :=
  ∃ a b r, readArg slots p.left = .ok a ∧ readArg slots p.right = .ok b ∧ p.relation = some r ∧
    ((r.holds a.toNat b.toNat ∧ dst = Frame.destination p.alternatives true) ∨ (¬ r.holds a.toNat b.toNat ∧ dst = Frame.destination p.alternatives false))

private theorem accepted {r : WordRelation} (found : r.holds x.toNat y.toNat)
    (left : readArg slots p.left = .ok x) (right : readArg slots p.right = .ok y)
    (edge : Accept p r dst) : Decides p slots dst := by
  rcases edge with ⟨e,y⟩|⟨e,n⟩
  · exact ⟨_,_,_,left,right,e,.inl ⟨found,y⟩⟩
  · exact ⟨_,_,_,left,right,e,.inr ⟨opposite found,n⟩⟩

theorem Pair.outcome (h : Pair p cmp a b y n)
    (left : readArg slots a = .ok x) (right : readArg slots b = .ok v) :
    p.Decides slots (if cmp.eval x v then y else n) := by
  have result := cmp.edge_sound x v
  rcases h with ⟨rfl,rfl,pass,fail⟩|⟨rfl,rfl,pass,fail⟩
  · apply accepted result left right
    cases bit : cmp.eval x v <;> simp [bit] <;> assumption
  · apply accepted (WordRelation.flip_sound result) right left
    cases bit : cmp.eval x v <;> simp [bit] <;> assumption

def Outcome (p : Predicate) (slots : Slots) (dst : Nat) (out : Reference.Effect) :=
  match p.destination with
  | none => p.Decides slots dst ∧ out.slots = slots
  | some result =>
    ∃ w : UInt64, p.Decides slots w.toNat ∧ out.ok = true ∧ out.slots = slots.set! result (some (.word w))

theorem Valid.run (predicate : Valid p s) (entry : s.read p.site = some (.step op y n))
    (ran : runOp policy slots m op = .ok out) :
    p.Outcome slots (if out.ok then y else n) out ∧ out.mem = m := by
  unfold Valid at predicate
  split at predicate <;> try contradiction
  all_goals
    rename_i ins
    simp only [entry,Option.some.injEq,IR.Instruction.step.injEq] at ins
    obtain ⟨rfl,rfl,rfl⟩ := ins
    obtain ⟨x,left,rest⟩ := Result.bind_ok ran
    obtain ⟨v,right,eq⟩ := Result.bind_ok rest
    obtain ⟨dest,pair⟩ := predicate
    have truth := pair.outcome left right
    simp only [Outcome,dest]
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
      p.Outcome slots j out ∧ out.mem = m := by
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
