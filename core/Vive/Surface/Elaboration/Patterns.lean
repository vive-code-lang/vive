-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types

namespace Vive.Surface.Elaboration

/- A refutable binding has one selected arm and one copy of its fallback for
   every other alternative. Compute the specified expansion size on the syntax
   tree; the native backend shares the actual fallback between those arms. -/
private structure Size where
  nodes : Nat := 0
  expansion : Nat := 0
  deriving Inhabited

private def Size.plus (a b : Size) : Size := ⟨a.nodes+b.nodes, a.expansion+b.expansion⟩

mutual
  private partial def exprSize (f : CheckedFunction) (env : TypeEnv) : Expr → Size
    | .name _ | .literal .. | .boolean .. => ⟨2,0⟩
    | .unary t (.literal _ _) => if t.text == "-" then ⟨2,0⟩ else ⟨4,0⟩
    | .unary _ x | .field x _ | .propagate _ x | .awaitTask _ x => (exprSize f env x).plus ⟨2,0⟩
    | .binary _ x y | .index x _ y => (exprSize f env x).plus (exprSize f env y) |>.plus ⟨2,0⟩
    | .window x _ y z => (exprSize f env x).plus (exprSize f env y) |>.plus (exprSize f env z) |>.plus ⟨2,0⟩
    | .call _ args => args.foldl (fun s a => s.plus (exprSize f env a)) ⟨2,0⟩
    | .matchValue _ value arms => arms.foldl (fun s (_,names,_,arm) =>
        s.plus (exprSize f env arm) |>.plus ⟨2+names.size,0⟩) ((exprSize f env value).plus ⟨3,0⟩)
    | .spawn _ body => (blockSize f env body).plus ⟨1,0⟩

  private partial def stmtSize (f : CheckedFunction) (env : TypeEnv) : Stmt → Size
    | .ret _ e => e.elim ⟨2,0⟩ (fun x => (exprSize f env x).plus ⟨2,0⟩)
    | .transfer _ => ⟨2,0⟩
    | .bind _ _ e | .assign _ e | .capture _ e | .assignField _ _ e => (exprSize f env e).plus ⟨2,0⟩
    | .usingOwner _ _ e | .unpack _ _ e => (exprSize f env e).plus ⟨3,0⟩
    | .store _ i e => (exprSize f env i).plus (exprSize f env e) |>.plus ⟨2,0⟩
    | .branch c yes no => (exprSize f env c).plus (blockSize f env yes) |>.plus (blockSize f env no) |>.plus ⟨2,0⟩
    | .loop c body | .count _ c body => (exprSize f env c).plus (blockSize f env body) |>.plus ⟨2,0⟩
    | .matchValue _ e arms => arms.foldl (fun s (_,_,body) => s.plus (blockSize f env body) |>.plus ⟨2,0⟩)
        ((exprSize f env e).plus ⟨3,0⟩)
    | .taskScope _ body => (blockSize f env body).plus ⟨1,0⟩
    | .patternBind _ _ e fallback =>
      let x := exprSize f env e
      let failure := blockSize f env fallback
      let others := (env.alternatives (f.info e).type).size - 1
      ⟨3 + x.nodes + failure.nodes, x.expansion + 2 + others * (2 + failure.nodes + failure.expansion)⟩

  private partial def blockSize (f : CheckedFunction) (env : TypeEnv) (xs : Array Stmt) : Size :=
    xs.foldl (fun s x => s.plus (stmtSize f env x)) ⟨1,0⟩
end

/-- Only procedures containing a pattern binding require this source-profile budget. -/
def patternCharge (path : String) (env : TypeEnv) (f : CheckedFunction) (used : Nat)
    (body : Array Stmt) : Except String Nat := do
  let mut count := used
  for x in body do
    count := count + (stmtSize f env x).expansion
    if count > 8192 then failAt path x.site "S_LIMIT" "scalar pattern binding expansion exceeds 8192 syntax nodes"
  return count

end Vive.Surface.Elaboration
