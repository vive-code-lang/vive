-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Catalog

namespace ViveProofs
open Vive.Core Vive.Compiler.Correspondence

/-- Every successfully forced catalog entry comes from the callback
    for a checked procedure with exactly the requested name. -/
theorem catalog_origin {p : Checked} {read : CheckedProc → Result (Option Frame.Source)}
    (found : (Catalog.ofProgram p read tables).lookup n = .ok authored) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ read q = .ok authored := by
  let put := fun (m : Std.HashMap String (Thunk (Result (Option Frame.Source)))) (q : CheckedProc) =>
    m.insert q.decl.name (Thunk.mk fun _ => read q)
  have aux (xs : List CheckedProc) (m : Std.HashMap String (Thunk (Result (Option Frame.Source))))
      {a} (h : (xs.foldl put m)[n]? = some a) :
      m[n]? = some a ∨ ∃ q ∈ xs, q.decl.name = n ∧ read q = a.get := by
    induction xs generalizing m with
    | nil => exact .inl h
    | cons q xs ih =>
      rcases ih _ h with here | ⟨u,inside,hit⟩
      · by_cases eq : q.decl.name = n
        · simp only [put,eq,Std.HashMap.getElem?_insert_self,Option.some.injEq] at here
          exact .inr ⟨q,by simp,eq,by rw [←here];rfl⟩
        · exact .inl (by simpa [put,Std.HashMap.getElem?_insert,eq] using here)
      · exact .inr ⟨u,by simp [inside],hit⟩
  simp only [Catalog.lookup,Catalog.ofProgram] at found
  split at found
  · rename_i hit
    rcases aux p.procs {} hit with bad | ⟨q,mem,nm,ok⟩
    · simp at bad
    · exact ⟨q,mem,nm,ok.trans found⟩
  · contradiction

end ViveProofs
