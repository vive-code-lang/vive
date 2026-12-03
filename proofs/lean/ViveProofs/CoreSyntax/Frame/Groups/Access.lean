-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Entry
import ViveProofs.CoreSyntax.Argument

/-! Group expansion retains every individual formal. An existing
    read-only requirement follows its formal to the first matching
    name after expansion. With distinct expanded names this is the
    original formal, including its role and qualifiers. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Source (Formal Field Signature)
open Vive.Frontend.Layouts (readOnly)

theorem Entry.keeps (h : Entry fs ns p q) (before : Field.slot f ∈ p) : Field.slot f ∈ q := by
  obtain ⟨_,parts,rfl⟩ := h
  obtain ⟨ys,mem,read⟩ := parts.target before
  exact List.mem_flatten.mpr ⟨ys,mem,by rw [show ys = [Field.slot f] from read]; simp⟩

theorem Entry.formal (h : Entry fs ns (s : Signature).entry (t : Signature).entry) (mem : f ∈ s.formals) : f ∈ t.formals :=
  Layouts.Index.formal_iff.mpr (h.keeps (Layouts.Index.formal_iff.mp mem))

private def locate (s : Signature) (out : List Formal) (i : Nat) :=
  match s.formals[i]? with
  | none => out.length
  | some f => (out.findIdx? (fun x : Formal => x.name == f.name)).getD out.length

def Shift (s : Signature) (out : List Formal) (i j : Nat) :=
  (∃ f, s.formals[i]? = some f ∧ Index (out.map Formal.name) f.name j) ∨
    (j = out.length ∧ ∀ f, s.formals[i]? = some f → f.name ∉ out.map Formal.name)

private theorem found (out : List Formal) (n : String) :
    out.findIdx? (·.name == n) = some i ↔ Index (out.map Formal.name) n i := by
  simp only [Index,List.length_map,List.getElem_map,List.findIdx?_eq_some_iff_getElem,beq_iff_eq]

private theorem shift (s : Signature) (out : List Formal) (i : Nat) : locate s out i = j ↔ Shift s out i j := by
  simp only [locate,Shift,←found]
  cases s.formals[i]? with
  | none => simp [eq_comm]
  | some f =>
    have off : f.name ∉ out.map Formal.name ↔ out.findIdx? (·.name == f.name) = none := by
      simp [List.findIdx?_eq_none_iff]
    simp only [Option.some.injEq,exists_eq_left',forall_eq']
    cases h : out.findIdx? (·.name == f.name) <;> simp_all
    exact eq_comm

def Access (s : Signature) (out : List Formal) (js : List Nat) := Layouts.Matches (Shift s out) s.requiredReadOnly js

theorem access_iff : readOnly s out = js ↔ Access s out js := by
  change s.requiredReadOnly.map (locate s out) = js ↔ _
  constructor
  · intro eq; subst js; exact .map (fun i => (shift ..).mp rfl) _
  · intro h
    unfold Access at h
    generalize s.requiredReadOnly = xs at h ⊢
    induction h with
    | nil => rfl
    | cons moved _ ih => rw [List.map_cons,(shift ..).mpr moved,ih]

theorem follows {k i : Nat} (h : Entry fs ns (s : Signature).entry (t : Signature).entry)
    (at_ : s.requiredReadOnly[k]? = some i) (original : s.formals[i]? = some x) :
    ∃ j : Nat, (readOnly s t.formals)[k]? = some j ∧ Index (t.formals.map Formal.name) x.name j := by
  have kept := h.formal (List.mem_of_getElem? original)
  have move := (shift s t.formals i).mp rfl
  rcases move with ⟨_,same,where_⟩ | ⟨_,no⟩
  · cases Option.some.inj (same.symm.trans original)
    exact ⟨_,by change (s.requiredReadOnly.map (locate s t.formals))[k]? = _; simp [at_],where_⟩
  · exact False.elim (no _ original (List.mem_map.mpr ⟨_,kept,rfl⟩))

theorem requirement {k i : Nat} (h : Entry fs ns (s : Signature).entry (t : Signature).entry)
    (unique : (t.formals.map Formal.name).Nodup) (at_ : s.requiredReadOnly[k]? = some i) (original : s.formals[i]? = some x) :
    ∃ j, (readOnly s t.formals)[k]? = some j ∧ t.formals[j]? = some x := by
  obtain ⟨j,at_,selected⟩ := follows h at_ original
  obtain ⟨bound,same,_⟩ := selected
  have lt : j < t.formals.length := by simpa using bound
  rw [List.getElem_map] at same
  have e := projected unique (List.getElem_mem lt) (h.formal (List.mem_of_getElem? original)) same
  exact ⟨j,at_,by rw [List.getElem?_eq_getElem lt,e]⟩

end ViveProofs.CoreSyntax.Schemas.Groups

