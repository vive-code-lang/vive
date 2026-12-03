-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operands.Rules

/-! The production operand reader takes precisely these delimiter steps. -/
namespace ViveProofs.Parser.Operands
open Vive.Surface

open scoped Pass.Recursion
open Pass.Recursion (loop)

private abbrev Acc := MProd (List String) (Array String)

private structure Reader (stops : List String) (step : Acc → Parse (ForInStep Acc))
    (finish : Token → Acc → Parse String) : Prop where
  code : Frame.parseWord stops = (peek >>= fun first => loop step ⟨[],#[]⟩ >>= finish first)
  read : ∀ stack vals s, step ⟨stack,vals⟩ s =
    if Stop stops stack (token s) then .ok (.done ⟨stack,vals⟩) s else
    match shift stack (token s).text with
    | some next => .ok (.yield ⟨next, vals.push (Frame.symbolText (token s))⟩) (advance s)
    | none => syntaxError (token s) s!"unexpected {(token s).text} in operand" (advance s)
  emit : ∀ first stack vals s, finish first ⟨stack,vals⟩ s =
    match stack with
    | expected :: _ => syntaxError (token s) s!"expected {expected}" s
    | [] => if vals.isEmpty then syntaxError first "expected an operand" s else .ok (String.join vals.toList) s

private theorem look (f : Token → Parse α) (s : Cursor) : (peek >>= f) s = f (token s) s := by
  simp only [bind, EStateM.bind, peek_eq]

private theorem skip (f : Unit → Parse α) (s : Cursor) : (discard take >>= f) s = f () (advance s) := by
  change ((take >>= fun _ => pure ()) >>= f) s = _
  simp only [bind, EStateM.bind, take_eq]
  rfl

private theorem bail (t : Token) (why : String) (f : β → Parse α) :
    (syntaxError t why >>= f) = syntaxError t why := rfl

private theorem reader (stops : List String) : ∃ step finish, Reader stops step finish := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · rw [Frame.parseWord]
    simp only [forIn_eq]
    exact rfl
  · intro stack vals s
    simp only [look, skip, pure_bind, bail, Bool.or_eq_true, Bool.and_eq_true,
      List.isEmpty_iff, List.contains_iff_mem, beq_iff_eq, Stop]
    split
    · rfl
    · simp only [skip]
      by_cases m : (token s).text ∈ ["(","[","<",">>",")","]",">"]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with e | e | e | e | e | e | e
        all_goals simp only [e, shift] <;> try rfl
        all_goals
          rcases stack with _ | ⟨x, _ | ⟨y, rest⟩⟩
          all_goals simp [List.take, List.drop] <;> (repeat' first | rfl | (split <;> simp_all))
      · simp at m
        simp [shift, m]; rfl
  · intro first stack vals s
    cases stack <;> simp only [look, pure_bind, bail]
    all_goals first | rfl | (split <;> rfl)

private theorem Reader.walk (h : Reader stops step finish) (w : Walk stops stack xs last)
    (at_ : input s = xs ++ rest) (vals : Array String) :
    loop step ⟨stack,vals⟩ s =
      loop step ⟨last,vals ++ (xs.map Frame.symbolText).toArray⟩ (forward s xs.length) := by
  induction w generalizing s vals with
  | empty => simp
  | next read moved more ih =>
    simp only [List.cons_append] at at_
    rw [loop]
    simp only [bind, EStateM.bind, h.read, head at_, if_neg read, moved]
    rw [ih (by rw [input_advance, at_]; rfl)]
    rw [List.map_cons, List.toArray_cons, ←Array.append_assoc, Array.append_singleton,
      List.length_cons, forward_advance]

/-- Given a prefix that runs up to its first boundary, the reader
    returns its precise result. A successful cursor points at the
    unconsumed token. An error carries that token's original location. -/
theorem at_boundary {next : Token} (split : input s = xs ++ next :: rest) (walk : Walk stops [] xs stack)
    (last : Terminal stops stack next) :
    (Frame.parseWord stops).finish s =
      (outcome stops s.path xs stack next).map (fun v => (v,forward s xs.length)) := by
  obtain ⟨step,finish,h⟩ := reader stops
  rw [Pass.finish, h.code]
  simp only [look, bind, EStateM.bind, peek_eq]
  rw [h.walk walk split, loop]
  simp only [bind, EStateM.bind, h.read, after split, Array.empty_append]
  by_cases done : Stop stops stack next
  · simp only [if_pos done, pure, EStateM.pure, h.emit, after split, outcome]
    cases stack with
    | cons want final => rfl
    | nil =>
      cases xs with
      | nil => rw [head split]; rfl
      | cons x xs => simp [render, Except.map]
  · have mismatch := last.resolve_left done
    simp only [outcome, if_neg done, mismatch]
    rfl

theorem result_iff (h : Ended (input s)) :
    (Frame.parseWord stops).finish s = r ↔
      ∃ xs stack next rest, input s = xs ++ next :: rest ∧ Walk stops [] xs stack ∧ Terminal stops stack next ∧
        (outcome stops s.path xs stack next).map (fun v => (v,forward s xs.length)) = r := by
  constructor
  · intro result
    obtain ⟨_,_,_,_,split,walk,last⟩ := h.until stops []
    exact ⟨_,_,_,_,split,walk,last,(at_boundary split walk last).symm.trans result⟩
  · rintro ⟨_,_,_,_,split,walk,last,rfl⟩
    exact at_boundary split walk last

/-- The input and result of one successful compound operand read. -/
def Word (stops : List String) (s : Cursor) (text : String) (t : Cursor) :=
  ∃ xs next rest, input s = xs ++ next :: rest ∧ Compound stops xs next ∧
    render xs = text ∧ t = forward s xs.length

theorem Word.reads (h : Word stops s text t) : Reads (Frame.parseWord stops) s text t := by
  obtain ⟨xs,_,_,split,⟨full,walk,done⟩,rfl,rfl⟩ := h
  rw [←finish_iff, at_boundary split walk (.inl done)]
  simp [outcome, done, full, Except.map]

theorem word_iff (h : Ended (input s)) : Reads (Frame.parseWord stops) s text t ↔ Word stops s text t := by
  refine ⟨?_, Word.reads⟩
  rw [←finish_iff, result_iff h]
  rintro ⟨xs,stack,next,rest,split,walk,last,eq⟩
  unfold outcome at eq
  by_cases stop : Stop stops stack next
  · rw [if_pos stop] at eq
    cases stack with
    | cons => contradiction
    | nil =>
      cases xs with
      | nil => contradiction
      | cons x tail =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
        exact ⟨_,_,_,split,⟨by simp,walk,stop⟩,rfl,rfl⟩
  · rw [if_neg stop] at eq
    contradiction

/-- A successful word consumes a positive number of tokens and leaves
    the cursor on a real terminator. Context and all auxiliary state
    are preserved. -/
theorem Word.cursor (h : Word stops s text t) :
    Span s t ∧ s.pos < t.pos ∧ t.pos < s.tokens.size ∧
      t = {s with pos := t.pos} ∧ Stop stops [] (token t) := by
  obtain ⟨xs,_,_,split,⟨live,_,done⟩,_,rfl⟩ := h
  have size := congrArg List.length split
  simp only [input, List.length_drop, Array.length_toList, List.length_append, List.length_cons] at size
  have nonempty : 0 < xs.length := by cases xs <;> first | contradiction | simp
  refine ⟨⟨rfl, Nat.le_add_right ..⟩, ?_, ?_, rfl, ?_⟩
  · change s.pos < s.pos + xs.length
    omega
  · change s.pos + xs.length < s.tokens.size
    omega
  · rw [after split]
    exact done

/-- Successful compound reads advance even for a cursor supplied
    without a final marker. This only needs the finite loop trace. -/
theorem progress (ok : Reads (Frame.parseWord stops) s text t) : Span s t ∧ s.pos < t.pos ∧ t = {s with pos := t.pos} := by
  obtain ⟨step,finish,h⟩ := reader stops
  rw [h.code, reads_bind] at ok
  obtain ⟨_,_,first,result⟩ := ok
  obtain ⟨rfl,rfl⟩ := reads_peek.mp first
  obtain ⟨⟨stack,vals⟩,end_,ran,emit⟩ := (reads_bind ..).mp result
  have used : end_ = forward s vals.size := by
    apply ((loop_iff step).mp ran).invariant (fun x u => u = forward s x.snd.size) rfl
    rintro ⟨st,v⟩ u y u' rfl read
    rw [Reads, h.read] at read
    split at read
    · cases read
      rfl
    · split at read
      · cases read
        simp [Parser.next, advance, forward, Nat.add_assoc]
      · contradiction
  rw [Reads, h.emit] at emit
  cases stack with
  | cons => contradiction
  | nil =>
    dsimp only at emit
    split at emit
    · contradiction
    · rename_i full
      cases emit
      rw [used]
      refine ⟨⟨rfl, Nat.le_add_right ..⟩, ?_, rfl⟩
      change s.pos < s.pos + vals.size
      change ¬ (vals.size == 0) = true at full
      simp only [beq_iff_eq] at full
      omega

end ViveProofs.Parser.Operands
