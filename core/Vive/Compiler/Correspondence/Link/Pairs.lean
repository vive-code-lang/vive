-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Core.IR.Program

namespace Vive.Compiler.Correspondence.Link
open Core

abbrev Paired (p q : Checked) (n m : String) (body : CheckedProc → CheckedProc → Prop) :=
  ∃ a b, p.findProc? n = some a ∧ q.findProc? m = some b ∧ body a b

/-- Small selections avoid preparing a table for the whole program. -/
@[inline] private def workers (p : Checked) (width : Nat) :
    {read : String → Option CheckedProc // ∀ n, read n = p.findProc? n} :=
  if width ≤ 32 then ⟨p.findProc?,fun _ => rfl⟩ else
    let table := p.proceduresByName
    ⟨fun n => table[n]?,p.proceduresByName_eq⟩

/-- Visit names in the proposed order. Each index selects the first worker
    in declaration order, including when a proposal repeats a name. -/
def checkPairs (p q : Checked) (names : List String) {body : CheckedProc → CheckedProc → Prop}
    (check : (a b : CheckedProc) → Result (PLift (body a b))) (missing : String → String)
    (rename : String → String := id) : Result (PLift (∀ n ∈ names, Paired p q n (rename n) body)) :=
  let width := names.length
  let left := workers p width
  let right := workers q width
  Certification.all (xs := names) fun n => do
    match before : left.val n, after : right.val (rename n) with
    | some a,some b =>
      let one ← check a b
      return ⟨a,b,(left.property n).symm.trans before,(right.property _).symm.trans after,one.down⟩
    | _,_ => throw (missing n)

end Vive.Compiler.Correspondence.Link
