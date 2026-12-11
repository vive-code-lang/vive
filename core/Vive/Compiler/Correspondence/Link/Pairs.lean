-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Link.Frame
import Vive.Core.IR.Program

namespace Vive.Compiler.Correspondence.Link
open Core

/-- Direct calls in the checked frame stay inside the named subprogram. -/
abbrev Closed (code : Array Instr) (names : List String) :=
  ∀ n ∈ code.toList.filterMap target, n ∈ names

@[inline] instance (code : Array Instr) (names : List String) [DecidablePred (· ∈ names)] :
    Decidable (Closed code names) :=
  decidable_of_iff (code.all fun ins => (target ins).all fun n => decide (n ∈ names)) (by
    rw [Array.all_eq_true_iff_forall_mem]
    constructor
    · intro all n mem
      obtain ⟨ins,inside,found⟩ := List.mem_filterMap.mp mem
      simpa [found] using all ins (Array.mem_toList.mp inside)
    · intro all ins inside
      cases found : target ins with
      | none => rfl
      | some n => simpa using all n (List.mem_filterMap.mpr ⟨ins,Array.mem_toList.mpr inside,found⟩))

theorem Closed.called {pc : Nat} (ok : Closed code names)
    (found : code[pc]? = some (.step (.call n ts args windows) yes no)) : n ∈ names :=
  ok n (List.mem_filterMap.mpr ⟨_,Array.mem_toList.mpr (Array.mem_of_getElem? found),rfl⟩)

abbrev Paired (p q : Checked) (n m : String) (body : CheckedProc → CheckedProc → Prop) :=
  ∃ a b, p.findProc? n = some a ∧ q.findProc? m = some b ∧ body a b

/-- Lookup returns the first declaration and the equation needed by the
    selected worker's certificate. -/
structure Workers (p : Checked) where
  find : (n : String) → {q : Option CheckedProc // p.findProc? n = q}

/-- Small selections avoid preparing a table for the whole program. -/
@[inline] def workers (p : Checked) (width : Nat) : Workers p :=
  if width ≤ 32 then ⟨fun n => ⟨p.findProc? n,rfl⟩⟩ else
    let table := p.proceduresByName
    ⟨fun n => ⟨table[n]?,(p.proceduresByName_eq n).symm⟩⟩

/-- Visit names in the proposed order. Each index selects the first worker
    in declaration order, including when a proposal repeats a name. -/
def checkPairs (p q : Checked) (names : List String) {body : CheckedProc → CheckedProc → Prop}
    (check : (a b : CheckedProc) → Result (PLift (body a b))) (missing : String → String)
    (rename : String → String := id) : Result (PLift (∀ n ∈ names, Paired p q n (rename n) body)) :=
  let width := names.length
  let left := workers p width
  let right := workers q width
  Certification.all (xs := names) fun n => do
    match left.find n, right.find (rename n) with
    | ⟨some a,before⟩,⟨some b,after⟩ =>
      let one ← check a b
      return ⟨a,b,before,after,one.down⟩
    | _,_ => throw (missing n)

end Vive.Compiler.Correspondence.Link
