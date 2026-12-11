-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Intro
import Lean.Meta.Tactic.Subst
import Lean.Meta.Match.MatcherApp.Basic
import Vive.Core.Check.OperandTypes

/-! The source resolver matches token lists against opcode spellings
    and arities. Expose the decision tree and prove its postcondition
    branch by branch, without a second table of spellings. -/
namespace Vive.Core.Check.OperandScope

open Result

private theorem choice {p : Prop} [Decidable p] {f : p → Result α} {g : ¬p → Result α}
    (a : ∀ h, Ensures Q (f h)) (b : ∀ h, Ensures Q (g h)) : Ensures Q (dite p f g) := by
  split <;> first | apply a | apply b

private theorem sequence {xs : List String} {nil : Result β} {cons : String → List String → Result β → Result β}
    (a : Ensures Q nil) (b : ∀ x xs h, Ensures Q (cons x xs h)) :
    Ensures Q (@List.rec _ (fun _ => Result β) nil cons xs) := by
  cases xs <;> first | exact a | apply b

private theorem reject_bind (msg : String) (k : α → Result β) :
    (throw msg >>= k) = throw msg := rfl

open Lean Meta Elab Tactic

/-- Postcondition on a resolver branch with all of its bound arguments. -/
private def claim (predicate action : Expr) : MetaM Expr := do
  forallTelescopeReducing (← inferType action) fun xs _ =>
    mkForallFVars xs (mkApp predicate (mkAppN action xs).headBeta)

private def branch (f : Expr → MetaM Expr) (action : Expr) : MetaM Expr := do
  forallTelescopeReducing (← inferType action) fun xs _ => do
    mkLambdaFVars xs (← f (mkAppN action xs))

/-- Prove the postcondition on the generated list matcher from abstract
    branch proofs. A literal test casts a branch along a string equality.
    Its motive may depend on the preceding mismatches, which become
    additional arguments after the cast. -/
private partial def derive (predicate : Expr) (alts proofs : Array Expr) (action : Expr) : MetaM Expr := do
  let action ← whnfCore action
  let fn := action.getAppFn
  let args := action.getAppArgs
  if let some i := alts.findIdx? (· == fn) then return mkAppN proofs[i]! args
  let recur := derive predicate alts proofs
  let applyRule := fun name inputs =>
    mkAppN (mkConst name predicate.getAppFn.constLevels!) (predicate.getAppArgs ++ inputs)
  if action.isAppOf ``Eq.rec then
    let proof ← branch recur args[3]!
    let motive ← withLocalDeclD `val args[0]! fun v => do
      withLocalDeclD `eq (← mkEq args[1]! v) fun eq => do
        let result := mkAppN fn (args[:4] ++ #[v,eq])
        mkLambdaFVars #[v,eq] (← claim predicate result)
    return mkAppN (← mkEqRec motive proof args[5]!) args[6:]
  if action.isAppOf ``dite then
    let left ← branch recur args[3]!
    let right ← branch recur args[4]!
    return applyRule ``choice (args[1:] ++ #[left,right])
  if action.isAppOf ``List.rec then
    let left ← recur args[2]!
    let right ← branch recur args[3]!
    return applyRule ``sequence #[args[4]!,args[2]!,args[3]!,left,right]
  if let .const name levels := fn then
    let info ← getConstInfo name
    if let some body := info.value? then
      return ← recur (mkAppN (body.instantiateLevelParams info.levelParams levels) args)
  throwError "unexpected node in token matcher {fn}"

private def spellings (tree : MatcherApp) : MetaM (Array Name) := do
  let fn := mkConst tree.matcherName tree.matcherLevels.toList
  let start := tree.params.size + 1 + tree.discrs.size
  forallTelescope (← inferType fn) fun xs _ => do
    (xs.extract start (start + tree.alts.size)).mapM fun alt => do
      let t ← inferType alt
      let some (.lit (.strVal s)) := t.find? (· matches .lit (.strVal _)) | return `fallback
      let key := ((s.replace "." "_").replace "-" "_").replace " " "_"
      return Name.mkSimple key

/-- A named pattern binds both the opcode and a proof of its literal
    spelling. Specialize that branch before following any guards. -/
private def introduceCase (goal : MVarId) (n : Nat) : TacticM (List MVarId) := do
  let (args,goal) ← goal.introN n
  let named ← goal.withContext do
    args.findM? fun h => do
      let t ← h.getType
      return t.isAppOf ``Eq && t.appArg!.isStringLit
  let some named := named | return [goal]
  let goal ← Lean.Meta.subst goal named
  evalTacticAt (← `(tactic| try simp +decide only [if_true,if_false])) goal

/-- Expose one postcondition per source alternative. Abstracting the
    branches first avoids repeating each fallback proof at every arity. -/
elab "tokenCases" : tactic => withMainContext do
  evalTactic (← `(tactic| try dsimp only []))
  let goal ← getMainGoal
  let target ← goal.getType
  let predicate := target.appFn!
  let some tree ← matchMatcherApp? target.appArg! | throwError "expected a token-list match"
  let generic ← withLocalDeclsD (tree.alts.map fun alt => (`alt,fun _ => inferType alt)) fun alts => do
    let expected ← alts.mapM fun a => do claim predicate a
    withLocalDeclsD (expected.map fun t => (`proof,fun _ => pure t)) fun proofs => do
      let proof ← derive predicate alts proofs ({tree with alts}).toExpr
      mkLambdaFVars (alts ++ proofs) proof
  let goals ← tree.alts.mapM fun alt => do mkFreshExprSyntheticOpaqueMVar (← claim predicate alt)
  goal.assign (mkAppN generic (tree.alts ++ goals))
  let mut cases := #[]
  for g in goals, n in tree.altNumParams, tag in (← spellings tree) do
    for id in (← introduceCase g.mvarId! n) do
      id.setTag tag
      cases := cases.push id
  replaceMainGoal cases.toList

macro "opcodeCases " decl:ident : tactic => `(tactic| (unfold $decl; tokenCases))

/-- Expose alternatives of the reader selected by the grammar. -/
elab "readerCases" : tactic => withMainContext do
  let reader := (← getMainTarget).appArg!.getAppFn.constName!
  evalTactic (← `(tactic| opcodeCases $(mkIdent reader)))

macro "sectionCases " decl:ident " using " rest:tacticSeq : tactic => `(tactic| (
  unfold $decl
  split
  all_goals first
    | (readerCases; case fallback => $rest)
    | $rest
))

syntax readRule := "(" ident " => " tacticSeq ")"

/-- Inspect the next monadic action in the resolver. Use the given
    postcondition for contextual operands and retain the success
    equation for other checks. -/
elab "readStep" rules:readRule* : tactic => withMainContext do
  let target ← getMainTarget
  unless target.isAppOf ``Ensures do throwError "expected a resolver postcondition"
  let action := target.appArg!
  let split_ ← `(tactic| split <;> try simp only [bind_assoc,pure_bind,reject_bind])
  if action.isAppOf ``Pure.pure then
    return ← evalTactic (← `(tactic| apply (ensures_pure _).mpr))
  let input := if action.isAppOf ``Bind.bind then action.appFn!.appArg! else action
  if input.isAppOf ``throw || input.isAppOf ``MonadExceptOf.throw then
    return ← evalTactic (← `(tactic| exact ensures_throw _))
  let fn := input.getAppFn.constName?.getD .anonymous
  if !action.isAppOf ``Bind.bind || input.isAppOf ``ite || (← getMatcherInfo? fn).isSome then
    return ← evalTactic split_
  for rule in rules do
    if let `(readRule| ($decl:ident => $body:tacticSeq)) := rule then
      if (← resolveGlobalConstNoOverload decl) == fn then return ← evalTactic body
  evalTactic (← `(tactic| apply ensures_bind.mpr; intro _ _))

/-- Remove unreachable continuations before splitting any decisions.
    Keep the requested witnesses from successful operand reads. -/
macro "readSteps" rules:readRule* : tactic => `(tactic| (
  try simp only [bind_assoc,pure_bind,reject_bind,malformedInstruction]
  repeat' readStep $rules*
))

/-- Retain the bounds and types established by lexical operand reads.
    Specific rules can refine an operand or handle a storage descriptor. -/
macro "typedReads" m:ident rules:readRule* : tactic => `(tactic| (
  readSteps $rules*
    (OperandScope.index => apply through (Matched.checkedIndex $m); rintro _ ⟨_,_⟩)
    (OperandScope.typed => apply through (Matched.checkedTyped $m); rintro _ ⟨_,_⟩)
    (OperandScope.word => apply through (Matched.checkedWord $m); intro _ _)
    (OperandScope.loan => apply through (Matched.checkedLoan $m); rintro _ ⟨_,_⟩)
    (OperandScope.ref => apply through (Matched.checkedRef $m); rintro _ ⟨_,_⟩)
))

/-- Interpret local slot facts in the final typing environment. -/
macro "operandsOf" m:ident rules:readRule* : tactic => `(tactic| (
  typedReads $m $rules*
    (expectTy => apply through (Matched.checksType $m); intro _ _)
    (Check.refElem => apply through (Matched.refElem $m); intro _ _)
  all_goals try contradiction
  all_goals try simp only [Matched.ty $m,Matched.origins $m,Matched.args $m] at *
  all_goals try split
))

/-- Direct operations have a shape determined by their slot types. -/
macro "directOperands" : tactic => `(tactic| (
  operandShape
  try dsimp only [Typing.Shape,Typing.Object,Typing.Host,Typing.Scalar]
  try simp_all [Ty.isExclusiveView,Ty.isBorrowed,show (Ty.slice .word).isIntegerSlice = true from rfl]
  repeat' first | assumption | rfl | constructor
))

end Vive.Core.Check.OperandScope
