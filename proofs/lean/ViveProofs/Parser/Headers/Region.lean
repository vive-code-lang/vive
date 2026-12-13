-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Binding

namespace ViveProofs.Parser.Headers.External
open Vive.Surface (Cursor)
open Vive.Surface.Frame.Logical (regionTarget singleExtent adapterName)
open Grammar.Lexical (Name)

/-- Regions bind either one field, two fields, or an initialization/edit worker. -/
def Region (s : Cursor) (words : List String) (t : Cursor) : Prop :=
  let op := (token s).text
  let tail := advance s
  let field := (token tail).text
  Name op false ∧
    if op ∈ ["edit","initialize"] ∧ field = "via" then
      ∃ worker next, Callback tail ["via",worker] next ∧ (token next).text = "<eof>" ∧
        [adapterName op,"-","via",worker] = words ∧ advance next = t
    else if field = "<eof>" then [op,singleExtent op] = words ∧ advance tail = t
    else Name field false ∧ (token (advance tail)).text = "<eof>" ∧
      [op,field] = words ∧ advance (advance tail) = t

theorem region_iff : Reads regionTarget s words t ↔ Region s words t := by
  simp [regionTarget,Region,reads_ite,accept_bind,callback_iff,←Grammar.Lexical.name_iff,and_assoc,exists_and_left]
  intro _
  by_cases worker : ((token s).text = "edit" ∨ (token s).text = "initialize") ∧ (token (advance s)).text = "via"
  · simp [worker.1,worker.2]
    constructor
    · rintro ⟨row,u,cb,step⟩
      split at step
      · simp at step
        exact ⟨_,u,cb,step.1.1,step.2,step.1.2⟩
      · simp at step
    · rintro ⟨name,u,cb,done,eq,rfl⟩
      exact ⟨["via",name],u,cb,by simp [done,eq]⟩
  · have no : ((token s).text = "edit" ∨ (token s).text = "initialize") → (token (advance s)).text ≠ "via" :=
      fun op via_ => worker ⟨op,via_⟩
    simp only [←and_assoc,worker,no,false_and,false_or,↓reduceIte]
    split <;> simp_all [and_comm,and_left_comm,and_assoc]

end ViveProofs.Parser.Headers.External
