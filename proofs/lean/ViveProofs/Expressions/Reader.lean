-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Expression.Framed
import ViveProofs.Expressions.Body
import ViveProofs.Expressions.Operators
import Vive.Core.ReferenceHistory
import ViveProofs.Surface.Frontend

/-! Recognize the word fragment of a source expression certificate. The
    certificate already ties the resolved syntax to the selected worker.
    The additional evidence lets clients use its tree-level semantics. -/
namespace ViveProofs.Expressions
open Vive.Surface (Expr Stmt)
open Vive.Core Vive.Core.Reference Vive.Compiler.Correspondence

private def readTree (c : Expression.Source) (e : Expr) : Option (PLift (WordTree c e)) :=
  match e with
  | .name _ => some ⟨.name⟩
  | .literal .. => some ⟨.literal⟩
  | .unary _ a => do return ⟨.unary (← readTree c a).down⟩
  | .binary _ a b => do return ⟨.binary (← readTree c a).down (← readTree c b).down⟩
  | .call t ⟨[a,.literal _ bits]⟩ => do
    let ⟨fn, chosen⟩ ← (c.packed? t).attach
    let ⟨_, width⟩ ← (IR.LaneWidth.ofBits? bits).attach
    if unary : fn.unary then return ⟨.packedUnary chosen unary width (← readTree c a).down⟩ else none
  | .call t ⟨[a,b,.literal _ bits]⟩ => do
    let ⟨fn, chosen⟩ ← (c.packed? t).attach
    let ⟨_, width⟩ ← (IR.LaneWidth.ofBits? bits).attach
    if binary : fn.unary = false then
      return ⟨.packedBinary chosen binary width (← readTree c a).down (← readTree c b).down⟩
    else none
  | .propagate _ (.call t args) => do return ⟨.propagate (← readTree c (.call t args)).down⟩
  | _ => none
termination_by sizeOf e

private def readBlock (c : Expression.Source) : (ss : List Stmt) → Option (PLift (WordBlock c ss))
  | [.ret _ (some e)] => do return ⟨.ret (← readTree c e).down⟩
  | .bind _ _ e :: ss => do return ⟨.bind (← readTree c e).down (← readBlock c ss).down⟩
  | .assign _ e :: ss => do return ⟨.assign (← readTree c e).down (← readBlock c ss).down⟩
  | _ => none

structure WordProcedure (c : Expression.Source) (q : CheckedProc) where
  translation : Expression.Certificate c q
  stmts : List Stmt
  body : Body c stmts
  fragment : WordBlock c stmts
  params : WordParameters c

/-- Classify the original expression tree of a checked translation. -/
def fromExpression (cert : Expression.Certificate c q) : Result (WordProcedure c q) := do
  match h : c.fn.decl.value with
  | .function d =>
    match b : d.body with
    | .statements stmts =>
      let some fragment := readBlock c stmts.toList | throw "requires bindings, assignments and a return of word expressions"
      if params : WordParameters c then
        return ⟨cert, stmts.toList, ⟨d, h, by simpa using b⟩, fragment.down, params⟩
      else throw "requires unsigned word parameters"
    | _ => throw "requires a statement body"
  | _ => throw "requires a function declaration"

/-- The result specified by the argument domains and original Surface body.
    A failed intermediate operation gives ordinary refusal. -/
def WordProcedure.answer (proc : WordProcedure c q) (args : Slots) : Option UInt64 :=
  result applyWord c args proc.stmts

/-- The selected Core worker terminates for every tuple of words. It takes
    the specified exit and leaves the physical result slot vacant on refusal.
    Sufficient fuel gives a stable frame and the entire original memory. -/
theorem WordProcedure.exec (proc : WordProcedure c q) (count : args.size = c.fn.params.size + 1)
    (words : Words c.fn.params.size args) (fresh : args[c.fn.params.size]? = some none) :
    ∃ cost out, (∀ k, Machine.exec p policy (k + cost) (Machine.frame q args) [] m =
      .ok (.returned (proc.answer args).isSome out, m)) ∧
      out[c.fn.params.size]? = some ((proc.answer args).map Value.word) := by
  obtain ⟨cost, out, ran, word⟩ := procedure_of_tree (p := p) (policy := policy) (m := m)
    (tree_of_operator operator) proc.translation proc.body proc.fragment proc.params count words fresh
  refine ⟨cost, out, ran, ?_⟩
  obtain ⟨_, path, _⟩ := history_of_exec (ran 0)
  have inside : c.fn.params.size < out.size := by rw [path.frame_size]; simp [entrySlots, count]; omega
  simpa [WordProcedure.answer, inside, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using word

namespace WordProcedure

/-- Look up the retained brace or logical definition and resolve its
    expression names exactly as in the selected graph. -/
def authored (tr : ViveProofs.Surface.Translation files root) : Result Expression.Source := do
  let c ← match ← fileSources files tr.input root with
    | .value c => pure c
    | .framed s => s.expression tr.input
  return c.concrete tr.selected.named

/-- An expression certificate tied to the source files and selected
    root. `checked.exec` gives its word result for every input tuple. -/
structure FileCertificate (files : Vive.Source.Files) (root : String) where
  translation : ViveProofs.Surface.Translation files root
  source : Expression.Source
  proc : CheckedProc
  lookup : authored translation = .ok source
  selected : translation.selected.graph.findProc? root = some proc
  checked : WordProcedure source proc

def certifyFile (files : Vive.Source.Files) (root : String) : Result (FileCertificate files root) := do
  let tr ← ViveProofs.Surface.certify files root
  match hs : authored tr, hp : tr.selected.graph.findProc? root with
  | .ok c, some q =>
    let word ← fromExpression (← Expression.certify c q)
    return ⟨tr, c, q, hs, hp, word⟩
  | .error e, _ => throw e
  | _, none => throw s!"'{root}': missing selected worker"

end WordProcedure

end ViveProofs.Expressions
