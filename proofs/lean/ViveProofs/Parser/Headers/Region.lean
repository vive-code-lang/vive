-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Binding

namespace ViveProofs.Parser.Headers.External
open Vive.Surface (Cursor)
open Vive.Surface.Frame.Logical (regionTarget singleExtent adapterName)
open Grammar.Lexical (Name)

/-- Regions bind either one field, two fields, or an initialization/edit worker. -/
def Region (s : Cursor) (out : List String × Array Vive.Surface.Token) (t : Cursor) : Prop :=
  let op := (token s).text
  let tail := advance s
  let field := (token tail).text
  let address := (token s).unquoted.text
  let extent := (token tail).unquoted.text
  Name address false ∧
    if op ∈ ["edit","initialize"] ∧ field = "via" then
      (token s).lexical ∧ ∃ worker tokens next, Callback tail (["via",worker],tokens) next ∧ (token next).text = "<eof>" ∧
        ([adapterName op,"-","via",worker],tokens) = out ∧ advance next = t
    else if field = "<eof>" then ([address,singleExtent (token s)],#[]) = out ∧ advance tail = t
    else Name extent false ∧ (token (advance tail)).text = "<eof>" ∧
      ([address,extent],#[]) = out ∧ advance (advance tail) = t

theorem region_iff : Reads regionTarget s words t ↔ Region s words t := by
  simp [regionTarget,Region,reads_ite,accept_bind,callback_iff,←Grammar.Lexical.name_iff,and_assoc,exists_and_left]
  intro _
  by_cases worker : ((token s).text = "edit" ∨ (token s).text = "initialize") ∧ (token (advance s)).text = "via"
  · simp [worker.1,worker.2]
    intro _
    constructor
    · rintro ⟨row,ts,u,cb,step⟩
      split at step
      · simp at step
        rename_i eq
        rw [eq] at cb
        exact ⟨_,_,u,cb,step.1.1,step.2,step.1.2⟩
      · simp at step
    · rintro ⟨name,ts,u,cb,done,eq,rfl⟩
      exact ⟨["via",name],ts,u,cb,by simp [done,eq]⟩
  · have no : ((token s).text = "edit" ∨ (token s).text = "initialize") → (token (advance s)).text ≠ "via" :=
      fun op via_ => worker ⟨op,via_⟩
    simp only [←and_assoc,worker,no,false_and,false_or,↓reduceIte]
    split <;> simp_all [and_comm,and_left_comm,and_assoc]

end ViveProofs.Parser.Headers.External
