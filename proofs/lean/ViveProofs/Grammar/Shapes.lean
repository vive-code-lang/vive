-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Derivation

/-!
A production parser can prove that it reads a particular sequence of
terminals and subproductions. To use that result with the published EBNF,
check that the production admits the indicated shape. Optional terms can
be omitted and a choice can select one branch. This check is sufficient
for language inclusion, independent of the lexical vocabulary.
-/
namespace ViveProofs.Grammar

private def parts : Rule → List Rule
  | .seq a b => parts a ++ parts b
  | r => [r]

private inductive Parts (g : Rules) (v : Vocabulary α) : List Rule → List α → Prop
  | nil : Parts g v [] []
  | cons : Derives g v r xs → Parts g v rs ys → Parts g v (r :: rs) (xs ++ ys)

private theorem Parts.join (l : Parts g v rs xs) (r : Parts g v ss ys) : Parts g v (rs ++ ss) (xs ++ ys) := by
  induction l with
  | nil => exact r
  | cons d _ ih => simpa [List.append_assoc] using Parts.cons d ih

private theorem Parts.cut {rs ss : List Rule} (h : Parts g v (rs ++ ss) xs) :
    ∃ left right, xs = left ++ right ∧ Parts g v rs left ∧ Parts g v ss right := by
  induction rs generalizing xs with
  | nil => exact ⟨[],xs,rfl,.nil,h⟩
  | cons r rs ih =>
    cases h with
    | cons first rest =>
      obtain ⟨l,t,rfl,mid,tail⟩ := ih rest
      exact ⟨_,_,(List.append_assoc ..).symm,.cons first mid,tail⟩

private theorem Parts.one (d : Derives g v r xs) : Parts g v [r] xs := by simpa using Parts.cons d .nil

private theorem Parts.single (p : Parts g v [r] xs) : Derives g v r xs := by
  cases p with
  | cons d tail => cases tail; simpa using d

private theorem Parts.of_rule (h : Derives g v r xs) : Parts g v (parts r) xs := by
  induction r generalizing xs with
  | seq a b ha hb =>
    cases h with
    | seq l r => exact Parts.join (ha l) (hb r)
  | literal _ | token _ | ref _ | alt _ _ | optional _ | many _ => exact Parts.one h

private def fits (r : Rule) (wanted : List Rule) : Bool :=
  if wanted = [r] then true else
    match r with
    | .seq a b => (List.range (wanted.length+1)).any fun n => fits a (wanted.take n) && fits b (wanted.drop n)
    | .alt a b => fits a wanted || fits b wanted
    | .optional a => wanted.isEmpty || fits a wanted || match wanted with
      | [.optional b] => fits a (parts b)
      | _ => false
    | .many a => wanted.isEmpty || fits a wanted || match wanted with
      | [.many b] => fits a (parts b)
      | _ => false
    | _ => false

private theorem mapOpt (f : ∀ {xs}, Derives g v a xs → Derives g v b xs)
    (d : Derives g v (.optional a) ys) : Derives g v (.optional b) ys :=
  match d with
  | .absent => .absent
  | .present head => .present (f head)

private theorem mapMany (f : ∀ {xs}, Derives g v a xs → Derives g v b xs)
    (d : Derives g v (.many a) ys) : Derives g v (.many b) ys := by
  generalize e : Rule.many a = r at d
  induction d <;> cases e
  case nil => exact .nil
  case more head _ _ ih => exact .more (f head) (ih rfl)

private theorem fits_sound (h : fits r rs) (d : Parts g v rs xs) : Derives g v r xs := by
  induction r generalizing rs xs with
  | seq a b ha hb =>
    simp only [fits] at h
    split at h
    · subst rs; exact d.single
    · obtain ⟨n,_,both⟩ := List.any_eq_true.mp h
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
      rw [← List.take_append_drop n rs] at d
      obtain ⟨_,_,rfl,left,right⟩ := d.cut
      exact .seq (ha l left) (hb r right)
  | alt a b ha hb =>
    simp only [fits] at h
    split at h
    · subst rs; exact d.single
    · rcases Bool.or_eq_true_iff.mp h with l | r
      · exact .left (ha l d)
      · exact .right (hb r d)
  | optional a ih | many a ih =>
    simp only [fits] at h
    split at h
    · subst rs; exact d.single
    · rcases Bool.or_eq_true_iff.mp h with raw | wrapped
      · rcases Bool.or_eq_true_iff.mp raw with l | r
        · simp at l
          subst rs
          cases d
          first | exact .absent | exact .nil
        · have term := ih r d
          first | exact .present term | simpa using Derives.more term .nil
      · split at wrapped
        · first | apply mapOpt (d := d.single) | apply mapMany (d := d.single)
          intro xs ds
          exact ih wrapped (Parts.of_rule ds)
        · contradiction
  | literal _ | token _ | ref _ =>
    simp [fits] at h
    subst rs
    exact d.single

/-- A syntactic form proved by a parser suffices to inhabit the named
    production. Its references are interpreted in the same grammar. -/
def Grants (g : Rules) (name : String) (shape : Rule) : Prop :=
  ∀ {α} (v : Vocabulary α) {xs}, Derives g v shape xs → Derives g v (.ref name) xs

def grants (g : Rules) (name : String) (shape : Rule) : Bool :=
  (g.lookup name).any (fits · (parts shape))

theorem grants_sound (h : grants g name shape) : Grants g name shape := by
  intro α v xs d
  cases hit : g.lookup name with
  | none => simp [grants, hit] at h
  | some r =>
    simp only [grants, hit, Option.any_some] at h
    exact .ref hit (fits_sound h (Parts.of_rule d))

def Supplies (g needs : Rules) : Prop := ∀ n r, (n,r) ∈ needs → Grants g n r

theorem supplies_append : Supplies g (xs ++ ys) ↔ Supplies g xs ∧ Supplies g ys := by
  constructor
  · intro h
    exact ⟨fun n r m => h n r (List.mem_append_left _ m),
      fun n r m => h n r (List.mem_append_right _ m)⟩
  · rintro ⟨l,r⟩ n shape m
    rcases List.mem_append.mp m with left | right
    · exact l n shape left
    · exact r n shape right

def supply (g needs : Rules) : Except String (PLift (Supplies g needs)) := do
  if h : needs.all (fun p => grants g p.1 p.2) then
    return ⟨fun _ _ m => grants_sound (List.all_eq_true.mp h _ m)⟩
  let missing := needs.find? fun p => !grants g p.1 p.2
  throw s!"missing syntax form in '{missing.map Prod.fst |>.getD ""}'"

end ViveProofs.Grammar
