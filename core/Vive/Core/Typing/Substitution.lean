-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Operands

/-! Substituting well-formed arguments into a record parameter list
    yields well-formed field representations. The top-level local flag
    tracks allowances specific to a scoped field. -/
namespace Vive.Core.Typing

def BindsTypes (readRecord : String → Option Record) (ps qs : List String) (b : List (String × Ty)) :=
  ∀ n ∈ ps, ∃ t, b.lookup n = some t ∧ Formed readRecord qs false t

theorem BindsTypes.zip (count : ts.length = ps.length) (valid : ∀ t ∈ ts, Formed readRecord qs false t) :
    BindsTypes readRecord ps qs (ps.zip ts) := by
  induction ps generalizing ts with
  | nil => simp [BindsTypes]
  | cons p ps ih =>
    cases ts with
    | nil => simp at count
    | cons t ts =>
      intro n mem
      by_cases same : n = p
      · subst n; exact ⟨t,by simp,valid t (.head _)⟩
      have tail := ih (by simpa using count) (fun x hx => valid x (.tail _ hx))
      obtain ⟨v,hit,ok⟩ := tail n ((List.mem_cons.mp mem).resolve_left same)
      have miss : (n == p) = false := by simpa using same
      exact ⟨v,by simpa [List.lookup, miss] using hit,ok⟩

theorem Formed.substitute (h : Formed readRecord ps localOK t) (bound : BindsTypes readRecord ps qs bs) :
    Formed readRecord qs localOK (t.subst bs) ∨ Formed readRecord qs false (t.subst bs) := by
  induction h <;> simp only [Ty.subst]
  case var n known =>
    obtain ⟨v,hit,valid⟩ := bound _ known
    rw [hit]; exact .inr valid
  case named known arity host methods anchored args ih =>
    left
    refine .named known (by simpa using arity) host methods anchored ?_
    intro t hit
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hit
    exact (ih u mem).elim id id
  all_goals left; constructor
  all_goals rename_i ih; exact ih.elim id id

/-- A stored field can itself be a borrow or be formed from a nominal
    payload, a scalar or owning storage. -/
def Representation (rs : List Record) (ps : List String) (t : Ty) :=
  t.isBorrowed ∨ ∃ b, Formed (findDecl? rs Record.name) ps b t

theorem Representation.nominal (rep : Representation rs ps (.named name args)) :
    ∃ r, findDecl? rs Record.name name = some r ∧ args.length = r.params.length ∧
      ∀ t ∈ args, Formed (findDecl? rs Record.name) ps false t := by
  rcases rep with loan | ⟨_,h⟩
  · cases loan
  cases h
  exact ⟨_,by assumption,by assumption,by assumption⟩

theorem Representation.variable (rep : Representation rs ps (.var n)) : n ∈ ps := by
  rcases rep with loan | ⟨_,h⟩
  · cases loan
  cases h
  assumption

theorem SlotType.representation (h : SlotType rs ps t) : Representation rs ps t := by
  cases t <;> first | exact .inl rfl | exact .inr ⟨_,h⟩

theorem FieldType.representation (h : FieldType rs r f) : Representation rs r.params f.ty := by
  simp only [FieldType] at h
  repeat' first | exact h.2.representation | exact SlotType.representation h | exact .inr ⟨_,h.1⟩ | split at h

theorem Representation.substitute (h : Representation rs ps t)
    (bound : BindsTypes (findDecl? rs Record.name) ps qs bs) : Representation rs qs (t.subst bs) := by
  rcases h with loan | ⟨flag,typed⟩
  · left; cases t <;> first | contradiction | simp [Ty.subst,Ty.isBorrowed]
  · right; cases typed.substitute bound <;> exact ⟨_,by assumption⟩

theorem Nominal.field (h : Nominal rs r) (count : args.length = r.params.length)
    (types : ∀ t ∈ args, Formed (findDecl? rs Record.name) ps false t)
    (member : u ∈ (r.fieldsAt args).map Field.ty) : Representation rs ps u := by
  obtain ⟨s,src,rfl⟩ := List.mem_map.mp member
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp src
  exact (h.2.2.2 f hf).representation.substitute (.zip count types)

end Vive.Core.Typing
