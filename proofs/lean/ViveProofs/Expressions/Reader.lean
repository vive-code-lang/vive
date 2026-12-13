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
open Vive.Surface (Expr)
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

private def readBlock (c : Expression.Source) : (ss : List Framed.Statement) → Option (PLift (WordBlock c ss))
  | [.returnValues true [e]] => do return ⟨.ret (← readTree c e).down⟩
  | .assign _ _ e :: ss => do return ⟨.assign (← readTree c e).down (← readBlock c ss).down⟩
  | _ => none

structure WordProcedure (c : Expression.Source) (q : CheckedProc) where
  translation : Expression.Certificate c q
  fragment : WordBlock c c.body
  params : c.params.all (·.2.ty == .word)

/-- Classify the original expression tree of a checked translation. -/
def fromExpression (cert : Expression.Certificate c q) : Result (WordProcedure c q) := do
  let some fragment := readBlock c c.body | throw "requires assignments and a return of word expressions"
  if params : c.params.all (·.2.ty == .word) then return ⟨cert,fragment.down,params⟩
  else throw "requires unsigned word parameters"

/-- The result specified by the original Surface body.
    A failed intermediate operation gives ordinary refusal. -/
def WordProcedure.answer (_proc : WordProcedure c q) (args : Slots) : Option UInt64 :=
  result applyWord c args

/-- The selected Core worker terminates for every tuple of words. It takes
    the specified exit and leaves the physical result slot vacant on refusal.
    Sufficient fuel gives a stable frame and the entire original memory. -/
theorem WordProcedure.exec (proc : WordProcedure c q) (count : args.size = c.params.size + 1)
    (words : Words c.params.size args) (fresh : args[c.params.size]? = some none) :
    ∃ cost out, (∀ k, Machine.exec p policy (k + cost) (Machine.frame q args) [] m =
      .ok (.returned (proc.answer args).isSome out, m)) ∧
      out[c.params.size]? = some ((proc.answer args).map Value.word) := by
  obtain ⟨cost, out, ran, word⟩ := procedure_of_tree (p := p) (policy := policy) (m := m)
    (tree_of_operator operator) proc.translation proc.fragment count words fresh
  refine ⟨cost, out, ran, ?_⟩
  obtain ⟨_, path, _⟩ := history_of_exec (ran 0)
  have inside : c.params.size < out.size := by rw [path.frame_size]; simp [entrySlots, count]; omega
  simpa [WordProcedure.answer, inside, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using word

namespace WordProcedure

/-- Look up the retained procedure and resolve its
    expression names exactly as in the selected graph. -/
def authored (tr : ViveProofs.Surface.Translation files root) : Result Expression.Source := do
  let s ← fileSources files tr.input root
  let c ← s.expression tr.input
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
