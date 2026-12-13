-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Dispatch

/-! # Lexical scopes of unconditional C loops

    Every parsed continue goes to its innermost enclosing loop
    header. A closing brace restores the previous scope. The
    negated exit-first form at the header has the same transition
    as the positive branch with its destinations reversed. -/
namespace ViveProofs.Renderer.Views.Forever
open Vive.C Vive.C.Views
open Scalar (Tokens)
open Vive.C.Views.Parser.Forever (header rows transfer skip descriptor)

private theorem inverted (get : Scalar.Lookup) (e : Scalar.Expr) :
    test get (.unary .logicalNot e) = (test get e).map (!·) := by
  unfold test
  rw [Scalar.Expr.eval]
  cases e.eval get
  · rfl
  · rename_i v
    by_cases zero : v.val = 0 <;> simp [Scalar.unary,Scalar.truth,zero,beq_eq_false_iff_ne]

theorem evaluation (b : Block) : (header b).eval vars slots m host = b.eval vars slots m host := by
  unfold header
  split
  · rename_i e no yes
    simp only [Block.eval,inverted]
    cases test (lookup vars slots) e with
    | none => rfl
    | some x => cases x <;> rfl
  · rfl

inductive Item : List String → Tokens → Block → Tokens → Prop where
  | restart : Item (label_::scope) (.name "continue" :: .symbol ";" :: rest) (.jump label_) (skip rest)
  | statement (read : Parser.labeled ts = some (b,rest)) : Item scope ts b rest

theorem restart : transfer stack (.name "continue" :: .symbol ";" :: tail) = some (b,rest) ↔
    ∃ l outer, stack = l::outer ∧ b = .jump l ∧ rest = skip tail := by
  cases stack <;> simp [transfer,eq_comm]

theorem item (got : transfer stack ts = some (b,rest)) : Item stack ts b rest := by
  unfold transfer at got
  split at got
  · cases stack
    · cases got
    · cases Option.some.inj got
      exact .restart
  · exact .statement got

inductive Scoped (vars : Vars) : List String → Tokens → List (String × Block) → Prop where
  | done : Scoped vars [] [.symbol "}"] []
  | close (rest : Scoped vars stack (skip after_) blocks) : Scoped vars (l::stack) (.symbol "}" :: after_) blocks
  | start (opened : Scalar.Parser.loopHeader? ts = some body)
      (stmt : Item (l::stack) body block after_) (rest : Scoped vars (l::stack) after_ blocks) :
      Scoped vars stack (.name l :: .symbol ":" :: ts) ((l,header (descriptor vars block)) :: blocks)
  | region (got : (Parser.Motion.region l ts <|> Parser.Iteration.region l ts) = some (part,tail)) (rest : Scoped vars stack (skip tail) blocks) :
      Scoped vars stack (.name l :: .symbol ":" :: ts) (part ++ blocks)
  | ordinary (outside : Scalar.Parser.loopHeader? ts = none)
      (stmt : Item stack ts block after_) (rest : Scoped vars stack after_ blocks) :
      Scoped vars stack (.name l :: .symbol ":" :: ts) ((l,descriptor vars block) :: blocks)

theorem decoded (got : rows vars k stack ts = some result_) : Scoped vars stack ts result_ := by
  induction k using Nat.strongRecOn generalizing stack ts result_ with
  | ind k ih =>
    unfold rows at got
    split at got
    · cases Option.some.inj got; exact .done
    · exact .close (ih _ (by omega) got)
    · obtain ⟨_,_,block⟩ := Option.bind_eq_some.mp got
      split at block
      · rename_i part tail parsed
        obtain ⟨steps,done,eq⟩ := Option.bind_eq_some.mp block
        cases Option.some.inj eq
        exact .region parsed (ih _ (by omega) done)
      split at block
      · rename_i body enter
        obtain ⟨⟨first,tail⟩,cur,more⟩ := Option.bind_eq_some.mp block
        obtain ⟨steps,done,eq⟩ := Option.bind_eq_some.mp more
        cases Option.some.inj eq
        exact .start enter (item cur) (ih _ (by omega) done)
      · rename_i miss
        obtain ⟨⟨first,tail⟩,cur,more⟩ := Option.bind_eq_some.mp block
        obtain ⟨steps,done,eq⟩ := Option.bind_eq_some.mp more
        cases Option.some.inj eq
        exact .ordinary miss (item cur) (ih _ (by omega) done)
    · contradiction

theorem issued (read : Parser.callable text = some f) :
    ∃ tokens start w, Packed.tokens text = some tokens ∧
      Scalar.Parser.beginning Parser.prologue Parser.declarations (Vive.C.Floating.Parser.expandLimits tokens) = some start ∧
      Scoped (start.args ++ start.locals) [] start.rest w.blocks ∧ f.worker = proposals w := by
  obtain ⟨⟨w,p⟩,got,rfl⟩ := Option.map_eq_some'.mp read
  obtain ⟨ts,first,_,tok,hdr,got⟩ := Scalar.Parser.bodyWith (Option.filter_eq_some.mp got).1
  obtain ⟨steps,read,eq⟩ := Option.map_eq_some'.mp got
  exact ⟨ts,first,w,tok,hdr,(Prod.mk.inj eq).2 ▸ decoded read,rfl⟩

end ViveProofs.Renderer.Views.Forever
