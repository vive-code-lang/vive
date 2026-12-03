-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Paths.Source
import ViveProofs.Scheduling.Copies.Table

namespace ViveProofs.Scheduling.Admission.Paths
open Vive.Core Reference

open Vive.Compiler.Correspondence.Selection (Names)
open Vive.Compiler.Correspondence.Lexical (frontendHints)

private structure Worker where
  key : String
  name : String
  context : Option String

private def called (name : String) : Instr → Bool
  | .step (.call n ..) .. => n == name
  | _ => false

private def line (q : CheckedProc) (pc : Nat) :=
  q.decl.body[pc]?.bind fun l => ((l.location.splitOn ":").getLast?).bind (·.toNat?)

/-- The emitted line is a hint. When several calls to the same
    worker share it, try their lexical order against the selected
    call order. The correspondence proof rechecks each candidate. -/
private def invocation (row : Node) (symbol : String → String) (q : CheckedProc) (pc : Nat) (name : String) : Option Edge :=
  let targets := row.edges.filter (fun edge => symbol edge.callee == name)
  let same := targets.filter (fun edge => some edge.position.1 == line q pc)
  let pool := if same.isEmpty then targets else same
  if pool.length ≤ 1 then pool.head? else
    let earlier := (List.range pc).filter (fun i => q.code[i]?.any (called name) && (same.isEmpty || line q i == line q pc))
    pool[earlier.length]?

private def target (s : Source) (symbol : String → String) (named : Std.HashSet String) (worker : Worker)
    (q : CheckedProc) (pc : Nat) (name : String) : Worker :=
  match worker.context with
  | none => ⟨name,name,none⟩
  | some label =>
    match (s.path label).bind (fun row => invocation row symbol q pc name) with
    | some edge => ⟨s.symbol symbol edge.label,name,some edge.label⟩
    | none =>
      if named.contains name then ⟨name,name,none⟩
      else ⟨label ++ "/" ++ name,name,some label⟩

/-- Discover only the copies reachable from the nominated worker.
    A generated helper belongs to its caller's lexical context.
    An authored callee without launch authority uses one identity. -/
def Source.propose (s : Source) (p : Checked) (names : Vive.Compiler.Correspondence.Selection.Names) (root entry : String) : Result Copies.Table := do
  let (_,symbol) ← frontendHints s.front names
  let named := s.front.checked.functions.foldl (fun (xs : Std.HashSet String) fn => xs.insert (symbol fn.decl.name.text)) {}
  let mut owners : Std.HashMap String String := ({} : Std.HashMap String String).insert entry entry
  let mut redirects : Std.HashMap (String × Nat) String := {}
  let mut rows : Array Worker := #[⟨entry,entry,some root⟩]
  for i in [:(s.paths.length+1)*p.procs.length] do
    let some row := rows[i]? | break
    let some q := p.findProc? row.name | throw s!"missing selected worker '{row.name}'"
    for (ins,pc) in q.code.toList.zipIdx do
      let .step (.call name ..) .. := ins | continue
      let next := target s symbol named row q pc name
      redirects := redirects.insert (row.key,pc) next.key
      unless owners.contains next.key do
        rows := rows.push next
        owners := owners.insert next.key next.name
  return ⟨rows.toList.map Worker.key,fun key => owners.getD key key,fun key i name => redirects.getD (key,i) name⟩

end ViveProofs.Scheduling.Admission.Paths
