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

private theorem projects_rule (r : Rule) (fresh : Symbol.lexical "" ∉ r.symbols) :
    Projects r r ∧ ∀ d, Projects (annotate r d).1 r := by
  induction r with
  | literal s =>
    refine ⟨.literal,?_⟩
    intro d
    unfold annotate
    split
    · exact .literal
    · split
      · rename_i closing
        have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp closing).1
        cases same
        exact .close
      · exact .literal
  | token k =>
    have ne : k ≠ "" := by rintro rfl; exact fresh (by simp [Rule.symbols])
    exact ⟨.token ne,fun _ => .token ne⟩
  | ref => exact ⟨.ref,fun _ => .ref⟩
  | seq a b ha hb =>
    simp [Rule.symbols] at fresh
    obtain ⟨a',l⟩ := ha fresh.1
    obtain ⟨b',r⟩ := hb fresh.2
    exact ⟨.seq a' b',fun d => .seq (l d) (r (annotate a d).2)⟩
  | alt _ _ ha hb =>
    simp [Rule.symbols] at fresh
    obtain ⟨a',l⟩ := ha fresh.1
    obtain ⟨b',r⟩ := hb fresh.2
    exact ⟨.alt a' b',fun _ => .alt (l 0) (r 0)⟩
  | optional _ ih =>
    obtain ⟨plain,body⟩ := ih fresh
    exact ⟨.optional plain,fun _ => .optional (body 0)⟩
  | many _ ih =>
    obtain ⟨plain,body⟩ := ih fresh
    exact ⟨.many plain,fun _ => .many (body 0)⟩

theorem lookup_roles (g : Rules) (n : String) :
    (rules g).lookup n = (g.lookup n).map mark := by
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
    refine ⟨r, rfl, (projects_rule r ?_).2 0⟩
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
  have pr : Projects r r := (projects_rule r fresh).1
  cases e : consume (rules g) (vocabulary v) t r xs with
  | none => simp [check, e] at h
  | some rest =>
    have eq : rest = [] := by simpa [check,e] using h
    simp [check,project closed pr e,eq]

theorem project_ref (closed : Closed g) (h : check (rules g) (vocabulary v) (.ref name) xs t) :
    check g v (.ref name) (xs.map Mark.token) t :=
  project_check closed (by simp [Rule.symbols]) h

private theorem keep (xs : List Token) : Expansion xs (xs.map Mark.raw) := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .keep ih

private theorem retain (closed : Closed g) (h : Grammar.Derives g v r xs) (pr : Projects p r) :
    Grammar.Derives (rules g) (vocabulary v) p (xs.map Mark.raw) := by
  induction h generalizing p with
  | literal lit =>
    cases pr with
    | literal => exact .literal lit
    | close => exact .token lit
  | token lex =>
    cases pr with
    | token ne => exact .token (by simpa [vocabulary,ne] using lex)
  | @ref name body xs hit _ ih =>
    cases pr
    have found : (rules g).lookup name = some (mark body) := by
      simp [lookup_roles,hit]
    obtain ⟨_,eq,roles⟩ := projects_ref closed found
    cases Option.some.inj (eq.symm.trans hit)
    exact .ref found (ih roles)
  | seq _ _ l r =>
    cases pr with
    | seq a b => rw [List.map_append]; exact .seq (l a) (r b)
  | left _ ih => cases pr with | alt a b => exact .left (ih a)
  | right _ ih => cases pr with | alt a b => exact .right (ih b)
  | absent => cases pr; exact .absent
  | nil => cases pr; exact .nil
  | present _ ih => cases pr with | optional a => exact .present (ih a)
  | more _ _ h ih =>
    cases pr with
    | many a => rw [List.map_append]; exact .more (h a) (ih (.many a))

/-- A derivation on the original tokens is also a derivation in the
angle-aware grammar, by keeping every token intact. -/
theorem Derives.ofRaw (closed : Closed g) (fresh : Symbol.lexical "" ∉ r.symbols) (h : Grammar.Derives g v r xs) :
    Derives g v r xs := by
  refine ⟨_,keep xs,retain closed h (projects_rule r fresh).1,?_⟩
  simpa [List.map_map,Function.comp_def,Mark.token] using h

theorem Derives.original (closed : Closed g) (h : Grammar.Derives g v (.ref name) xs) :
    Derives g v (.ref name) xs := Derives.ofRaw closed (by simp [Rule.symbols]) h

end ViveProofs.Grammar.Angles
