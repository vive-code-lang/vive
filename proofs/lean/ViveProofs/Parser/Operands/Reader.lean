-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operands.Rules
import ViveProofs.Parser.Syntax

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
  · rw [Frame.parseWord,Frame.collectWord]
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

private theorem segment_head (h : Segment s.tokens s.pos (tok :: xs) i) :
    token s = tok ∧ Segment (advance s).tokens (advance s).pos xs i := by
  cases h; exact ⟨rfl,by assumption⟩

private theorem segment_of_input {tok : Token} (h : input s = xs ++ tok :: tail) :
    Segment s.tokens s.pos xs (s.pos + xs.length) := by
  have n := congrArg List.length h
  simp [input] at n
  have span := Segment.extract s.tokens s.pos (s.pos + xs.length) (by omega) (by omega)
  change Segment _ _ ((input s).take _) _ at span
  simpa [h,show s.pos+xs.length-s.pos=xs.length by omega] using span

private theorem Reader.walk (h : Reader stops step finish) (w : Walk stops stack xs last)
    (at_ : Segment s.tokens s.pos xs i) (vals : Array String) :
    loop step ⟨stack,vals⟩ s =
      loop step ⟨last,vals ++ (xs.map Frame.symbolText).toArray⟩ (forward s xs.length) := by
  induction w generalizing s vals with
  | empty => simp
  | next read moved more ih =>
    obtain ⟨head,rest⟩ := segment_head at_
    rw [loop]
    simp only [bind, EStateM.bind, h.read, head, if_neg read, moved]
    rw [ih rest]
    rw [List.map_cons, List.toArray_cons, ←Array.append_assoc, Array.append_singleton,
      List.length_cons, forward_advance]

private theorem at_cursor {next : Token} (segment : Segment s.tokens s.pos xs i) (hit : token (forward s xs.length) = next) (walk : Walk stops [] xs stack)
    (last : Terminal stops stack next) :
    (Frame.parseWord stops).finish s =
      (outcome stops s.path xs stack next).map (fun v => (v,forward s xs.length)) := by
  obtain ⟨step,finish,h⟩ := reader stops
  rw [Pass.finish, h.code]
  simp only [look, bind, EStateM.bind, peek_eq]
  rw [h.walk walk segment, loop]
  simp only [bind, EStateM.bind, h.read, hit, Array.empty_append]
  by_cases done : Stop stops stack next
  · simp only [if_pos done, pure, EStateM.pure, h.emit, hit, outcome]
    cases stack with
    | cons want final => rfl
    | nil =>
      cases xs with
      | nil => simp only [List.length_nil,forward_zero] at hit; rw [hit]; rfl
      | cons x xs => simp [render, Except.map]
  · have mismatch := last.resolve_left done
    simp only [outcome, if_neg done, mismatch]
    rfl

/-- Given a prefix that runs up to its first boundary, the reader
    returns its precise result. A successful cursor points at the
    unconsumed token. An error carries that token's original location. -/
theorem at_boundary {next : Token} (split : input s = xs ++ next :: rest) (walk : Walk stops [] xs stack)
    (last : Terminal stops stack next) :
    (Frame.parseWord stops).finish s =
      (outcome stops s.path xs stack next).map (fun v => (v,forward s xs.length)) := by
  exact at_cursor (segment_of_input split) (after split) walk last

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

/-- The same compound grammar expressed on the cursor's consumed
    segment. It composes with enclosing readers before requiring any
    assumption about the input stream or its final marker. -/
def Operand (stops : List String) (s : Cursor) (text : String) (t : Cursor) :=
  ∃ xs, Segment s.tokens s.pos xs t.pos ∧ Compound stops xs (token t) ∧
    render xs = text ∧ t = forward s xs.length

private theorem Reader.trace (r : Reader stops step finish) (h : Steps (fun a => Reads (step a)) x s y t) :
    ∃ xs, Segment s.tokens s.pos xs t.pos ∧ t = forward s xs.length ∧ Walk stops x.fst xs y.fst ∧
      Stop stops y.fst (token t) ∧ y.snd.toList = x.snd.toList ++ xs.map Frame.symbolText := by
  induction h with
  | @done x s y t seen =>
    obtain ⟨stack,vals⟩ := x
    rw [Reads,r.read] at seen
    split at seen
    · rename_i stop
      cases seen
      exact ⟨[],.nil,rfl,.empty,stop,by simp⟩
    · split at seen <;> cases seen
  | @more x s y t z u seen _ ih =>
    obtain ⟨stack,vals⟩ := x
    rw [Reads,r.read] at seen
    split at seen
    · cases seen
    · rename_i more
      split at seen
      · rename_i next move
        cases seen
        obtain ⟨xs,seg,eq,scan,stop,parts⟩ := ih
        exact ⟨token s :: xs, .next seg, by simpa using eq, .next more move scan, stop, by simpa using parts⟩
      · cases seen

theorem Operand.reads (w : Operand stops s text t) : Reads (Frame.parseWord stops) s text t := by
  obtain ⟨xs,seg,⟨full,walk,done⟩,rfl,rfl⟩ := w
  rw [←finish_iff,at_cursor seg rfl walk (.inl done)]
  simp [outcome,done,full,Except.map]

theorem operand_iff : Reads (Frame.parseWord stops) s text t ↔ Operand stops s text t := by
  refine ⟨?_,Operand.reads⟩
  intro ok
  obtain ⟨step,finish,h⟩ := reader stops
  rw [h.code, reads_bind] at ok
  obtain ⟨_,_,first,result⟩ := ok
  obtain ⟨rfl,rfl⟩ := reads_peek.mp first
  obtain ⟨⟨stack,vals⟩,end_,ran,emit⟩ := (reads_bind ..).mp result
  obtain ⟨xs,seg,eq,scan,stop,parts⟩ := h.trace ((loop_iff step).mp ran)
  have same : vals.toList = xs.map Frame.symbolText := parts
  rw [Reads, h.emit] at emit
  cases stack with
  | cons => contradiction
  | nil =>
    dsimp only at emit
    split at emit
    · contradiction
    · rename_i full
      cases emit
      have source : xs ≠ [] := by
        rintro rfl
        have nil_ : vals = #[] := by simpa using same
        simp [nil_] at full
      exact ⟨xs,seg,⟨source,scan,stop⟩,congrArg String.join same.symm,eq⟩

theorem operand_word (live : Ended (input s)) : Operand stops s text t ↔ Word stops s text t :=
  operand_iff.symm.trans (word_iff live)

/-- Successful compound reads advance even for a cursor supplied
    without a final marker. -/
theorem progress (ok : Reads (Frame.parseWord stops) s text t) : Span s t ∧ s.pos < t.pos ∧ t = {s with pos := t.pos} := by
  obtain ⟨xs,_,⟨full,_⟩,_,rfl⟩ := operand_iff.mp ok
  have size : 0 < xs.length := by cases xs <;> first | contradiction | simp
  exact ⟨⟨rfl,Nat.le_add_right ..⟩,Nat.lt_add_of_pos_right size,rfl⟩

theorem Operand.span (h : Operand stops s x t) : Span s t := (progress h.reads).1

def TypeOperand (stops : List String) (s : Cursor) (text : String) (t : Cursor) :=
  Operand stops s text t ∧ WholeNumbers t.tokens s.pos t.pos

theorem typeOperand_iff : Reads (Frame.typeOperand (Frame.parseWord stops)) s text t ↔ TypeOperand stops s text t := by
  unfold Frame.typeOperand TypeOperand Vive.Surface.Parser.checkNumerals
  simp [operand_iff,and_assoc]
  constructor
  · rintro ⟨value,u,read,returned⟩
    cases split : Vive.Surface.Parser.splitNumber? u.tokens s.pos u.pos <;> simp [split] at returned
    obtain ⟨rfl,rfl⟩ := returned
    exact ⟨read,(splitNumber_iff ..).mp split⟩
  · rintro ⟨read,whole⟩
    exact ⟨text,t,read,by simp [(splitNumber_iff ..).mpr whole]⟩

theorem TypeOperand.span (h : TypeOperand stops s text t) : Span s t := h.1.span

end ViveProofs.Parser.Operands
