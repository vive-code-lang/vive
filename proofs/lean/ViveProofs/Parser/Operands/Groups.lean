-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operands.Arguments

/-! Production parenthesized argument groups. -/
namespace ViveProofs.Parser.Operands
open Vive.Surface

open scoped Pass.Recursion
open Pass.Recursion (loop)

private inductive Piece (symbol : String → α) (arg : Parse α) (nested : Parse (List α)) : Relation (List α)
  | single (plain : ¬Grouped s) (read : Reads arg s x u) : Piece symbol arg nested s [x] u
  | group (grouped : Grouped s) (inside : Reads nested (advance s) xs u) :
      Piece symbol arg nested s (symbol "(" :: xs ++ [symbol ")"]) u

private def Follow (acc : Array α) (u : Cursor) (flag : ForInStep (Array α)) (t : Cursor) :=
  ((token u).text = ")" ∧ flag = .done acc ∧ t = advance u) ∨
  ((token u).text = "," ∧ flag = .yield acc ∧ t = advance u)

private theorem sep {acc : Array α} :
    (¬(token u).text = ")" ∧ (token u).text = "," ∧ ForInStep.yield acc = flag ∧ advance u = t ∨
      (token u).text = ")" ∧ ForInStep.done acc = flag ∧ advance u = t) ↔ Follow acc u flag t := by
  unfold Follow
  constructor
  · rintro (⟨_,c,rfl,rfl⟩ | ⟨c,rfl,rfl⟩)
    · exact .inr ⟨c,rfl,rfl⟩
    · exact .inl ⟨c,rfl,rfl⟩
  · rintro (⟨c,rfl,rfl⟩ | ⟨c,rfl,rfl⟩)
    · exact .inr ⟨c,rfl,rfl⟩
    · exact .inl ⟨by rw [c]; decide,c,rfl,rfl⟩

private def Move (symbol : String → α) (arg : Parse α) (nested : Parse (List α))
    (acc : Array α) (s : Cursor) (flag : ForInStep (Array α)) (t : Cursor) :=
  ∃ xs u, Piece symbol arg nested s xs u ∧ Follow (acc ++ xs.toArray) u flag t

private abbrev Shell α := Parse (List α) → Parse (List α)
private abbrev Step α := Parse (List α) → Array α → Parse (ForInStep (Array α))

private structure Layers [Inhabited α] (symbol : String → α) (arg : Parse α) (shell : Shell α) (step : Step α) : Prop where
  sound : ∀ (p : Parse (List α) → Prop), Lean.Order.admissible p →
    (∀ inner, p inner → p (shell inner)) → p (Frame.parseOperands symbol arg)
  unfold : Frame.parseOperands symbol arg = shell (Frame.parseOperands symbol arg)
  code : ∀ inner, shell inner = (expect "(" >>= fun _ => accept ")" >>= fun done =>
    if done then pure [] else loop (step inner) #[] >>= fun vals => pure vals.toList)
  move : ∀ inner vals s flag t, Reads (step inner vals) s flag t ↔ Move symbol arg inner vals s flag t

private theorem layers [Inhabited α] (symbol : String → α) (arg : Parse α) :
    ∃ shell step, Layers symbol arg shell step := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  rotate_left 2
  · exact Frame.parseOperands.fixpoint_induct symbol arg
  · exact Frame.parseOperands.eq_def symbol arg
  · intro inner
    simp only [forIn_eq, pure_bind]
    exact rfl
  · intro inner acc s flag t
    simp only [accept_bind, reads_bind, reads_discard, reads_peek, reads_peekAt, reads_take,
      reads_expect, reads_pure, reads_ite, Bool.and_eq_true, beq_iff_eq, and_assoc, exists_and_left, exists_eq_left']
    simp [and_assoc, exists_and_left]

    simp only [sep]
    constructor
    · rintro (⟨label,open_,xs,u,inside,sep⟩ | ⟨plain,x,u,atom,sep⟩)
      · exact ⟨_,u,.group ⟨label,open_⟩ inside,sep⟩
      · exact ⟨_,u,.single (fun h => plain h.1 h.2) atom,by simpa using sep⟩
    · rintro ⟨xs,u,piece,sep⟩
      cases piece with
      | group h r => exact .inl ⟨h.1,h.2,_,u,r,sep⟩
      | single plain hit => exact .inr ⟨fun a b => plain ⟨a,b⟩,_,u,hit,by simpa using sep⟩

private theorem Layers.reads [Inhabited α] {symbol : String → α} (h : Layers symbol arg shell step) :
    Reads (shell inner) s xs t ↔ (token s).text = "(" ∧
      (((token (advance s)).text = ")" ∧ xs = [] ∧ t = advance (advance s)) ∨
       ((token (advance s)).text ≠ ")" ∧ Steps (Move symbol arg inner) #[] (advance s) xs.toArray t)) := by
  rw [h.code]
  simp only [reads_bind, reads_expect, accept_bind, reads_pure, Bool.false_eq_true, if_true, if_false,
    loop_iff, Steps.congr (h.move inner)]
  simp [and_assoc, exists_and_left]

  intro _
  have list_eq (vals : Array α) : vals.toList = xs ↔ vals = xs.toArray := Array.toList_inj (ys := xs.toArray)
  simp only [loop_iff, Steps.congr (h.move inner), list_eq]
  simp [or_comm, eq_comm]

private theorem Piece.withTail (p : Piece symbol arg inner s xs u)
    (nested : Sound (Arguments symbol (Reads arg) .list) inner)
    (tail : Arguments symbol (Reads arg) .tail u ys t) :
    Arguments symbol (Reads arg) .item s (xs ++ ys) t := by
  cases p with
  | single ok hit => exact .single ok hit tail
  | group yes read => simpa [List.append_assoc] using Arguments.group yes (nested _ _ _ read) tail

private theorem items (run : Steps (Move symbol arg inner) acc s out t)
    (nested : Sound (Arguments symbol (Reads arg) .list) inner) :
    ∃ xs, Arguments symbol (Reads arg) .item s xs t ∧ out = acc ++ xs.toArray := by
  induction run with
  | done move =>
    obtain ⟨xs,u,p,sep⟩ := move
    rcases sep with ⟨right,eq,rfl⟩ | ⟨_,no,_⟩
    · exact ⟨xs,by simpa using p.withTail nested (.close right),ForInStep.done.inj eq⟩
    · contradiction
  | more move _ ih =>
    obtain ⟨xs,u,p,sep⟩ := move
    rcases sep with ⟨_,no,_⟩ | ⟨comma,eq,rfl⟩
    · contradiction
    · obtain ⟨ys,more,end_⟩ := ih
      refine ⟨xs ++ ys,p.withTail nested (.comma comma more),?_⟩
      rw [end_, ForInStep.yield.inj eq, ←List.append_toArray, Array.append_assoc]

private theorem Layers.parse [Inhabited α] {symbol : String → α} (h : Layers symbol arg shell step) :
    Sound (Arguments symbol (Reads arg) .list) (Frame.parseOperands symbol arg) := by
  refine h.sound (Sound (Arguments symbol (Reads arg) .list)) (sound_admissible _) ?_
  intro inner nested s xs t read
  obtain ⟨left,info⟩ := h.reads.mp read
  rcases info with ⟨right,rfl,rfl⟩ | ⟨more,run⟩
  · exact .empty left right
  · obtain ⟨ys,values,eq⟩ := items run nested
    have same : xs = ys := by simpa using eq
    cases same
    exact .nonempty left more values

/-- A derivation for each stage supplies its continuation in the parser.
    Entry values extend any previously accumulated items. -/
private def Builds (symbol : String → α) (arg : Parse α) (inner : Parse (List α))
    (stage : Stage) (s : Cursor) (xs : List α) (t : Cursor) :=
  match stage with
  | .list => Reads inner s xs t
  | .item => ∀ acc, Steps (Move symbol arg inner) acc s (acc ++ xs.toArray) t
  | .tail => ∀ {u ys}, Piece symbol arg inner u ys s →
      ∀ acc, Steps (Move symbol arg inner) acc u (acc ++ (ys ++ xs).toArray) t

private theorem Layers.realize [Inhabited α] {symbol : String → α} (h : Layers symbol arg shell step)
    (r : Arguments symbol (Reads arg) stage s xs t) :
    Builds symbol arg (Frame.parseOperands symbol arg) stage s xs t := by
  induction r with
  | empty left right =>
    rw [Builds, h.unfold, h.reads]
    exact ⟨left, .inl ⟨right,rfl,rfl⟩⟩
  | nonempty left more _ ih =>
    rw [Builds, h.unfold, h.reads]
    exact ⟨left, .inr ⟨more,by simpa using ih #[]⟩⟩
  | single plain value _ tail => exact tail (.single plain value)
  | group grouped _ _ inside tail =>
    intro acc
    simpa [List.append_assoc] using tail (.group grouped inside) acc
  | close right =>
    intro u ys piece acc
    rw [List.append_nil]
    exact .done ⟨_,_,piece,.inl ⟨right,rfl,rfl⟩⟩
  | comma comma _ ih =>
    intro u ys piece acc
    rw [←List.append_toArray, ←Array.append_assoc]
    exact .more ⟨_,_,piece,.inr ⟨comma,rfl,rfl⟩⟩ (ih _)

/-- The actual recursive argument reader implements the group grammar
    for any argument parser and any representation of group delimiters. -/
theorem operands_iff [Inhabited α] (symbol : String → α) (arg : Parse α) :
    Reads (Frame.parseOperands symbol arg) s xs t ↔ Arguments symbol (Reads arg) .list s xs t := by
  obtain ⟨_,_,h⟩ := layers symbol arg
  exact ⟨h.parse _ _ _, fun r => h.realize r⟩

end ViveProofs.Parser.Operands
