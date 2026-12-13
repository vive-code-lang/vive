-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Spelling

/-! Canonical type applications retain their constructor and each
    ordered argument when read by the source grammar. Nested argument
    lists are balanced before the outer separator is emitted. -/
namespace ViveProofs.CoreSyntax.Types.Rendering
open Grammar.Lexical

def Tight (cs : List Char) := ∀ c ∈ cs, c.isWhitespace = false

structure Token (s : String) : Prop where
  full : s.toList ≠ []
  tight : Tight s.toList
  balanced : Part 0 s.toList

theorem Token.trimmed (h : Token s) : Trimmed s.toList s :=
  ⟨by rw [strip_eq h.tight]; rfl,h.full⟩

def Literal (c : Char) := c.isWhitespace = false ∧ c ≠ ',' ∧ c ≠ '<' ∧ c ≠ '>'

private theorem word (cs : List Char) (plain : ∀ c ∈ cs, Literal c) : Part 0 cs := by
  induction cs with
  | nil => exact .stop
  | cons c cs ih =>
    obtain ⟨⟨_,a,b,d⟩,tail⟩ := List.forall_mem_cons.mp plain
    exact .step (.other a b d) (ih tail)

theorem Token.literal (full : s.toList ≠ []) (plain : ∀ c ∈ s.toList, Literal c) : Token s :=
  ⟨full,fun c m => (plain c m).1,word _ plain⟩

theorem Token.name (h : Header.Name s) : Token s := by
  obtain ⟨c,cs,shown,_⟩ := h.first
  refine literal (by rw [shown]; simp) (fun ch mem => ⟨unspaced h ch mem,?_,?_,?_⟩)
  all_goals rintro rfl; exact h.excludes (by unfold Subsequent Initial; decide) mem

theorem Token.symbol (h : Header.Symbol s) : Token s := by
  rcases h with h | ⟨key,rfl,h⟩
  · exact .name h
  obtain ⟨_,tight,part⟩ := Token.name h
  constructor
  · simp [String.toList,String.data_append]
  · exact symbol_unspaced (.inr ⟨key,rfl,h⟩)
  · change Part 0 ('#' :: '`' :: key.toList)
    exact .step (.other (by decide) (by decide) (by decide)) (.step (.other (by decide) (by decide) (by decide)) part)

private theorem under (s : Shift n c m) (d : Nat) : Shift (d+n) c (d+m) := by
  cases s <;> constructor <;> assumption

private theorem follow (part : Part n xs) (suffix : Part d ys) : Part (d+n) (xs ++ ys) := by
  induction part with
  | stop => exact suffix
  | step s _ ih => exact .step (under s d) ih

private def joined (xs : List String) := (String.intercalate "," xs).toList

private theorem join (more : xs ≠ []) : joined (x::xs) = x.toList ++ ',' :: joined xs := by
  unfold joined
  rw [Text.intercalate_cons _ _ _ more]
  change (x.toList ++ [',']) ++ _ = _
  rw [List.append_assoc]
  rfl

structure Bundle (xs : List String) : Prop where
  split : Arguments (joined xs) xs
  tight : Tight (joined xs)
  closes : Part 1 (joined xs ++ ['>'])

private theorem bundle {xs : List String} (full : xs ≠ []) (all_ : ∀ x ∈ xs, Token x) : Bundle xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨t,others⟩ := List.forall_mem_cons.mp all_
    by_cases empty : xs = []
    · subst xs
      exact ⟨.last t.balanced t.trimmed,t.tight,follow t.balanced (.step .leave .stop)⟩
    obtain ⟨split_,tight,close⟩ := ih empty others
    constructor
    · rw [join empty]
      exact .more t.balanced t.trimmed split_
    · rw [join empty]
      exact List.forall_mem_append.mpr ⟨t.tight,List.forall_mem_cons.mpr ⟨rfl,tight⟩⟩
    · rw [join empty,List.append_assoc]
      exact follow t.balanced (.step .inside close)

private theorem form {n : String} (more : xs ≠ []) :
    (applied n xs).toList = n.toList ++ '<' :: (joined xs ++ ['>']) := by
  unfold applied
  rw [if_neg (mt List.isEmpty_iff.mp more)]
  change ((n.toList ++ ['<']) ++ joined xs) ++ ['>'] = _
  simp [List.append_assoc]

theorem Token.applied (base : Token name_) (args : ∀ x ∈ xs, Token x) : Token (Types.applied name_ xs) := by
  by_cases empty : xs = []
  · subst xs; exact base
  obtain ⟨_,tight,closes⟩ := bundle empty args
  constructor <;> rw [form empty]
  · simp
  · exact List.forall_mem_append.mpr ⟨base.tight,List.forall_mem_cons.mpr
        ⟨rfl,List.forall_mem_append.mpr ⟨tight,by simp⟩⟩⟩
  · exact follow base.balanced (.step .enter closes)

private theorem plain_name {cs} (h : Header.Symbol n) : Plain (n.toList ++ '<' :: cs) := by
  have none_ := h.excludes (c := '.') (by unfold Subsequent Initial; decide) (by decide)
  have angle := h.excludes (c := '<') (by unfold Subsequent Initial; decide) (by decide)
  let keep : Char → Bool := (· != '<')
  rintro ⟨tail,eq⟩
  have split_ := congrArg (List.takeWhile keep) eq
  have ok : ∀ c ∈ n.toList, keep c := by intro c mem; simp [keep]; rintro rfl; exact angle mem
  rw [List.takeWhile_append_of_pos ok] at split_
  change n.toList ++ [] = "slice.".toList ++ tail.takeWhile keep at split_
  rw [List.append_nil] at split_
  rw [split_] at none_
  exact none_ (List.mem_append_left _ (by decide))

/-- The production parser reads every well-named application of
    packed arguments, with exact operand boundaries and order. -/
theorem symbol_application (h : Header.Symbol n) (args : ∀ x ∈ xs, Token x) : Application (Types.applied n xs) n xs := by
  by_cases empty : xs = []
  · subst xs; exact symbol_atom h
  have packed := Token.applied (Token.symbol h) args
  unfold Application
  rw [strip_eq packed.tight,form empty]
  refine .app (plain_name h) ?_ (bundle empty args).split
  exact ⟨h.excludes (by unfold Subsequent Initial; decide) (by decide),by rw [strip_eq (symbol_unspaced h)]; rfl,h⟩

theorem application (h : Header.Name n) (args : ∀ x ∈ xs, Token x) : Application (Types.applied n xs) n xs :=
  symbol_application (.inl h) args

/-- Delimited applications can be recovered even when their outer tag is
    an internal encoding rather than a source identifier. -/
theorem headName {name_ : String} (h : '<' ∉ name_.toList) :
    (Types.applied name_ xs).toList.takeWhile (· != '<') = name_.toList := by
  have keep : ∀ c ∈ name_.toList, c != '<' := by
    intro c mem; simp; rintro rfl; exact h mem
  by_cases e : xs = []
  · subst xs; exact by simpa using (List.takeWhile_append_of_pos (l₂ := []) keep)
  rw [form e,List.takeWhile_append_of_pos keep]
  change name_.toList ++ [] = _
  simp

theorem applied_inj (left : '<' ∉ n.toList) (right : '<' ∉ m.toList)
    (p : ∀ x ∈ xs, Token x) (q : ∀ y ∈ ys, Token y)
    (eq : Types.applied n xs = Types.applied m ys) : n = m ∧ xs = ys := by
  have same := congrArg (fun s : String => s.toList.takeWhile (· != '<')) eq
  dsimp only at same
  rw [headName left,headName right] at same
  have name_ : n = m := congrArg String.mk same
  subst m
  refine ⟨rfl,?_⟩
  have rendered := congrArg String.toList eq
  by_cases a : xs = [] <;> by_cases b : ys = []
  · exact a.trans b.symm
  · subst xs
    rw [form b] at rendered
    change n.toList = _ at rendered
    exact (left (rendered.symm ▸ List.mem_append_right _ List.mem_cons_self)).elim
  · subst ys
    rw [form a] at rendered
    change _ = n.toList at rendered
    exact (left (rendered ▸ List.mem_append_right _ List.mem_cons_self)).elim
  · rw [form a,form b] at rendered
    have args := List.append_cancel_right (List.cons.inj (List.append_cancel_left rendered)).2
    have a' := (bundle a p).split
    have b' := (bundle b q).split
    rw [args] at a'
    have h₁ := (arguments_iff (spelling := String.mk (joined ys))).mpr a'
    have h₂ := (arguments_iff (spelling := String.mk (joined ys))).mpr b'
    exact Except.ok.inj (h₁.symm.trans h₂)

end ViveProofs.CoreSyntax.Types.Rendering
