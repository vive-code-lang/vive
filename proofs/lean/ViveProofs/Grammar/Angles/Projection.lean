-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Angles
import ViveProofs.Grammar.Closure

/-! Erasing angle roles from a checked tree preserves the tree's validity
    under the original grammar. A closed EBNF reserves the empty token
    class, used internally for a type closer. -/
namespace ViveProofs.Grammar.Angles
open Vive.Surface (Token)

private inductive Projects : Rule → Rule → Prop where
  | literal : Projects (.literal s) (.literal s)
  | close : Projects (.token "") (.literal ">")
  | token : k ≠ "" → Projects (.token k) (.token k)
  | ref : Projects (.ref n) (.ref n)
  | seq : Projects a' a → Projects b' b → Projects (.seq a' b') (.seq a b)
  | alt : Projects a' a → Projects b' b → Projects (.alt a' b') (.alt a b)
  | optional : Projects a' a → Projects (.optional a') (.optional a)
  | many : Projects a' a → Projects (.many a') (.many a)

private theorem projects_rule (r : Rule) (active : Bool) (fresh : Symbol.lexical "" ∉ r.symbols) :
    Projects (if active then mark r else r) r := by
  induction r with
  | literal s =>
    cases active
    · exact .literal
    · by_cases eq : s = ">"
      · subst s; exact .close
      · simpa [mark,eq] using (Projects.literal (s := s))
  | token k =>
    have ne : k ≠ "" := by rintro rfl; exact fresh (by simp [Rule.symbols])
    cases active <;> exact .token ne
  | ref => cases active <;> exact .ref
  | alt a b ha hb | seq a b ha hb =>
    simp [Rule.symbols] at fresh
    specialize ha fresh.1
    specialize hb fresh.2
    cases active <;> first | exact .alt ha hb | exact .seq ha hb
  | optional a ih | many a ih =>
    specialize ih fresh
    cases active <;> first | exact .many ih | exact .optional ih

private theorem lookup_roles (g : Rules) (n : String) :
    (rules g).lookup n = (g.lookup n).map fun r => if closes n then mark r else r := by
  induction g with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, r⟩
    change ((k,_) :: rules ps).lookup n = _
    cases h : n == k
    · simpa [List.lookup_cons,h] using ih
    · cases beq_iff_eq.mp h
      simp

private theorem projects_ref (closed : Closed g) (h : (rules g).lookup n = some r') :
    ∃ r, g.lookup n = some r ∧ Projects r' r := by
  rw [lookup_roles] at h
  cases eq : g.lookup n with
  | none => simp [eq] at h
  | some r =>
    simp only [eq, Option.map, Option.some.injEq] at h
    subst r'
    refine ⟨r, rfl, projects_rule r (closes n) ?_⟩
    intro impossible
    have allowed : "" ∈ lexicalClasses := closed.bodies (n,r) (closed.lookup_iff.mp eq) _ impossible
    simp [lexicalClasses] at allowed

private theorem leaf (pr : Projects r' r) (h : consume (rules g) (vocabulary v) .leaf r' xs = some rest) :
    consume g v .leaf r (xs.map Mark.token) = some (rest.map Mark.token) := by
  cases xs with
  | nil => cases pr <;> simp [consume] at h
  | cons x xs =>
    cases pr <;> simp [consume] at h ⊢
    case literal => cases x <;> simp_all [vocabulary,Mark.token]
    case close => simpa [vocabulary] using And.intro h.1 (congrArg (List.map Mark.token) h.2)
    case token ne => cases x <;> simp_all [vocabulary,Mark.token]

private theorem project (closed : Closed g) (pr : Projects r' r)
    (h : consume (rules g) (vocabulary v) t r' xs = some rest) :
    consume g v t r (xs.map Mark.token) = some (rest.map Mark.token) := by
  induction t generalizing r r' xs rest with
  | leaf => exact leaf pr h
  | empty => cases pr <;> simp_all [consume]
  | ref _ ih =>
    cases pr <;> simp [consume,Option.bind_eq_some] at h ⊢
    obtain ⟨_, read, body⟩ := h
    obtain ⟨_, found, roles⟩ := projects_ref closed read
    exact ⟨_, found, ih roles body⟩
  | seq _ _ hl hr =>
    cases pr <;> simp [consume,Option.bind_eq_some] at h ⊢
    rename_i a b
    obtain ⟨_, before, after⟩ := h
    exact ⟨_, hl a before, hr b after⟩
  | left _ ih | right _ ih | some _ ih =>
    cases pr <;> simp [consume] at h ⊢
    exact ih (by assumption) h
  | more _ _ hl hr =>
    cases pr <;> simp [consume,Option.bind_eq_some] at h ⊢
    rename_i a
    obtain ⟨_, before, after⟩ := h
    exact ⟨_, hl a before, hr (.many a) after⟩

theorem project_check (closed : Closed g) (fresh : Symbol.lexical "" ∉ r.symbols)
    (h : check (rules g) (vocabulary v) r xs t) :
    check g v r (xs.map Mark.token) t := by
  have pr : Projects r r := projects_rule r false fresh
  cases e : consume (rules g) (vocabulary v) t r xs with
  | none => simp [check, e] at h
  | some rest =>
    have eq : rest = [] := by simpa [check,e] using h
    simp [check,project closed pr e,eq]

theorem project_ref (closed : Closed g) (h : check (rules g) (vocabulary v) (.ref name) xs t) :
    check g v (.ref name) (xs.map Mark.token) t :=
  project_check closed (by simp [Rule.symbols]) h

end ViveProofs.Grammar.Angles
