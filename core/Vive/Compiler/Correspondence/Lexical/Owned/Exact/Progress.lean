-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Rank
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Visit

/-!
# Accessibility to the next observation

The ordinary rank settles an acyclic graph. For the remaining
cycles, try the strict index tests at backedges. A successful check
settles the loop head by induction on the unsigned index slack.
The final rank checks all remaining edges.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

namespace Progress

private def backward (q : CheckedProc) (pc : Nat) :=
  Analysis.Indexed.anyArray q.code fun i instr => i > pc && match instr with
    | .jump dst => dst == pc
    | .step _ y n => y == pc || n == pc
    | _ => false

private def cursor (table : Table g q) (pc : Nat) : Option (PLift (Settled g q pc)) := do
  let some (.step (.cmp .lt (.reg i) n) ..) := q.code[pc]? | none
  guard (backward q pc)
  let bound := match n with
    | .reg k => Atom.input k
    | .lit v => .literal v
  (checkHeader table ⟨pc,i,bound⟩).toOption

private def extend (table : Table g q) (pc : Nat) : Table g q :=
  if pc ∈ table.positions then table else
  match table.closed pc <|> cursor table pc with
  | none => table
  | some ok => ⟨pc :: table.positions,List.forall_mem_cons.mpr ⟨ok.down,table.known⟩⟩

private def passes (indices : List Nat) : Nat → Table g q → Table g q
  | 0, t => t
  | fuel+1,t =>
    let next := indices.foldl extend t
    if next.positions.length == t.positions.length then t else passes indices fuel next

def scan (g : Checked) (q : CheckedProc) : Table g q :=
  passes (List.range q.code.size).reverse q.code.size ⟨[],by simp [Covered]⟩

end Progress

def progress (g : Checked) (q : CheckedProc) : Result (PLift (∀ i, Settled g q i)) :=
  match rank g q with
  | .ok r => .ok ⟨r.settled (by simp [Covered])⟩
  | .error _ => do
    let seen := Progress.scan g q
    let r ← rank g q seen.positions
    return ⟨r.settled seen.known⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
