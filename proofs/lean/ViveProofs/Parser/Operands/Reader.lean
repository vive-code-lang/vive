-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operands.Rules
import ViveProofs.Parser.Syntax

/-! The production operand reader takes precisely these delimiter steps. -/
namespace ViveProofs.Parser.Operands
open Vive.Surface

open scoped Pass.Recursion
open Pass.Recursion (loop)

private abbrev Acc (α : Type) := MProd (List String) α

private structure Reader (stops : List String) (initial : α) (push : α → Token → α)
    (value : Token → α → Parse β) (step : Acc α → Parse (ForInStep (Acc α)))
    (finish : Token → Acc α → Parse β) : Prop where
  code : Frame.foldWord stops initial push value = (peek >>= fun first => loop step ⟨[],initial⟩ >>= finish first)
  read : ∀ stack vals s, step ⟨stack,vals⟩ s =
    if Stop stops stack (token s) then .ok (.done ⟨stack,vals⟩) s else
    match shift stack (token s).text with
    | some next => .ok (.yield ⟨next, push vals (token s)⟩) (advance s)
    | none => syntaxError (token s) s!"unexpected {(token s).text} in operand" (advance s)
  emit : ∀ first stack vals s, finish first ⟨stack,vals⟩ s =
    match stack with
    | expected :: _ => syntaxError (token s) s!"expected {expected}" s
    | [] => value first vals s

private theorem look (f : Token → Parse α) (s : Cursor) : (peek >>= f) s = f (token s) s := by
  simp only [bind, EStateM.bind, peek_eq]

private theorem skip (f : Unit → Parse α) (s : Cursor) : (discard take >>= f) s = f () (advance s) := by
  change ((take >>= fun _ => pure ()) >>= f) s = _
  simp only [bind, EStateM.bind, take_eq]
  rfl

private theorem bail (t : Token) (why : String) (f : β → Parse α) :
    (syntaxError t why >>= f) = syntaxError t why := rfl

private theorem reader (stops : List String) (initial : α) (push : α → Token → α)
    (value : Token → α → Parse β) : ∃ step finish, Reader stops initial push value step finish := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · rw [Frame.foldWord]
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

private theorem Reader.walk (h : Reader stops initial push value step finish) (w : Walk stops stack xs last)
    (at_ : Segment s.tokens s.pos xs i) (vals) :
    loop step ⟨stack,vals⟩ s =
      loop step ⟨last,xs.foldl push vals⟩ (forward s xs.length) := by
  induction w generalizing s vals with
  | empty => simp
  | next read moved more ih =>
    obtain ⟨head,rest⟩ := segment_head at_
    rw [loop]
    simp only [bind, EStateM.bind, h.read, head, if_neg read, moved]
    rw [ih rest]
    rw [List.foldl_cons, List.length_cons, forward_advance]

private def pushWord (parts : Array String) (t : Token) := parts.push (Frame.symbolText t)
/-- Keep the independent spelling rule in terms of the preceding
    fragments. The production reader stores just their summary. -/
def summary (parts : Array String) : Frame.OperandText :=
  ⟨String.join parts.toList,parts.isEmpty,parts.contains "@"⟩

private theorem streamed (spelling : Frame.OperandText → Token → String) (xs : List Token) :
    xs.foldl (Frame.OperandText.push spelling) {} =
      summary (xs.foldl (fun parts t => parts.push (spelling (summary parts) t)) #[]) := by
  rw [← show summary #[] = {} by simp [summary,String.join]]
  apply List.foldl_hom summary
  intro parts t
  unfold Frame.OperandText.push
  generalize spelling (summary parts) t = fragment
  simp [summary,String.join,List.foldl_append]
  simp only [Bool.beq_eq_decide_eq,eq_comm (a := fragment)]

private def textWord (first : Token) (word : Frame.OperandText) : Parse String := do
  if word.isEmpty then syntaxError first "expected an operand"
  return word.text

private abbrev plainText := Frame.OperandText.push (fun _ => Frame.symbolText)

private theorem parsed : Frame.parseWord stops = Frame.foldWord stops {} plainText textWord := rfl

private theorem spell (xs : List Token) (vals : Array String) :
    xs.foldl pushWord vals = vals ++ (xs.map Frame.symbolText).toArray := by
  induction xs generalizing vals with
  | nil => simp
  | cons t xs ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.toArray_cons,←Array.append_assoc,Array.append_singleton]
    rfl

private theorem plain_stream (xs : List Token) :
    xs.foldl plainText {} = summary (xs.map Frame.symbolText).toArray := by
  rw [plainText,streamed]
  change summary (xs.foldl pushWord #[]) = _
  rw [spell,Array.empty_append]

private theorem textWord_eq :
    textWord first (summary vals) s = if vals.isEmpty then syntaxError first "expected an operand" s else .ok (String.join vals.toList) s := by
  simp only [textWord,summary]
  split <;> rfl

private theorem at_cursor {next : Token} (segment : Segment s.tokens s.pos xs i) (hit : token (forward s xs.length) = next) (walk : Walk stops [] xs stack)
    (last : Terminal stops stack next) :
    (Frame.parseWord stops).finish s =
      (outcome stops s.path xs stack next).map (fun v => (v,forward s xs.length)) := by
  obtain ⟨step,finish,h⟩ := reader stops {} plainText textWord
  rw [Pass.finish, parsed, h.code]
  simp only [look, bind, EStateM.bind, peek_eq]
  rw [h.walk walk segment, loop]
  simp only [bind, EStateM.bind, h.read, hit, plain_stream]
  by_cases done : Stop stops stack next
  · simp only [if_pos done, pure, EStateM.pure, h.emit, textWord_eq, hit, outcome]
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

/-- A line slice can end without an explicit delimiter or EOF. Scanning
    that whole slice leaves the cursor at its end or reports the error there. -/
theorem at_slice_end (bound : s.pos ≤ s.tokens.size) (walk : Walk stops [] (input s) stack) :
    (Frame.parseWord stops).finish s =
      (outcome stops s.path (input s) stack (Cursor.terminal s.tokens)).map
        (fun v => (v, {s with pos := s.tokens.size})) := by
  have n : (input s).length = s.tokens.size - s.pos := by simp [input]
  have span := Segment.extract s.tokens s.pos s.tokens.size bound (Nat.le_refl _)
  change Segment _ _ ((input s).take _) _ at span
  rw [← n, List.take_length] at span
  have end_ : forward s (input s).length = {s with pos := s.tokens.size} := by
    simp [forward, n, Nat.add_sub_of_le bound]
  have last : token (forward s (input s).length) = Cursor.terminal s.tokens := by
    simp [end_, token]
  rw [←end_]
  exact at_cursor span last walk (.inl (.inr rfl))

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

private theorem Reader.trace (r : Reader stops initial push value step finish) (h : Steps (fun a => Reads (step a)) x s y t) :
    ∃ xs, Segment s.tokens s.pos xs t.pos ∧ t = forward s xs.length ∧ Walk stops x.fst xs y.fst ∧
      Stop stops y.fst (token t) ∧ y.snd = xs.foldl push x.snd := by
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

/-- Accumulating a value or observing the boundary does not affect which
    delimiter-balanced segment the production reader consumes. -/
theorem foldWord_iff :
    Reads (Frame.foldWord stops initial push value) s result t ↔
      ∃ xs u, Segment s.tokens s.pos xs u.pos ∧ u = forward s xs.length ∧
        Walk stops [] xs [] ∧ Stop stops [] (token u) ∧
        Reads (value (token s) (xs.foldl push initial)) u result t := by
  obtain ⟨step,finish,h⟩ := reader stops initial push value
  constructor
  · intro ok
    rw [h.code, reads_bind] at ok
    obtain ⟨_,_,first,body⟩ := ok
    obtain ⟨rfl,rfl⟩ := reads_peek.mp first
    obtain ⟨⟨stack,vals⟩,end_,ran,emit⟩ := (reads_bind ..).mp body
    obtain ⟨xs,seg,eq,walk,stop,parts⟩ := h.trace ((loop_iff step).mp ran)
    change vals = xs.foldl push initial at parts
    rw [Reads,h.emit,parts] at emit
    cases stack with
    | cons => contradiction
    | nil => exact ⟨xs,end_,seg,eq,walk,stop,emit⟩
  · rintro ⟨xs,_,seg,rfl,walk,done,emit⟩
    rw [Reads,h.code]
    simp only [look,bind,EStateM.bind,peek_eq]
    rw [h.walk walk seg,loop]
    simpa only [Reads,bind,EStateM.bind,h.read,if_pos done,pure,EStateM.pure,h.emit] using emit

/-- A context-sensitive spelling changes the text, but consumes the same
    nonempty, delimiter-balanced segment. -/
def Collected (stops : List String) (spell : Array String → Token → String)
    (s : Cursor) (text : String) (t : Cursor) :=
  ∃ xs, Segment s.tokens s.pos xs t.pos ∧ Compound stops xs (token t) ∧
    String.join (xs.foldl (fun parts w => parts.push (spell parts w)) #[]).toList = text ∧
    t = forward s xs.length

theorem collectWord_iff : Reads (Frame.collectWord stops spelling) s text t ↔
    Collected stops (fun parts w => spelling (summary parts) w) s text t := by
  let push := fun (parts : Array String) w => parts.push (spelling (summary parts) w)
  have size (xs : List Token) (parts : Array String) :
      (xs.foldl push parts).size = parts.size + xs.length := by
    induction xs generalizing parts with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons,ih]; simp [push]; omega
  have filled (xs : List Token) (full : xs ≠ []) : (xs.foldl push #[]).isEmpty = false := by
    simp [Array.isEmpty, size, full]
  change Reads (Frame.foldWord stops {} (Frame.OperandText.push spelling) textWord) _ _ _ ↔ _
  rw [foldWord_iff]
  constructor
  · rintro ⟨xs,_,seg,eq,walk,stop,emit⟩
    rw [Reads,streamed,textWord_eq] at emit
    change (if (xs.foldl push #[]).isEmpty then _ else _) = _ at emit
    have full : xs ≠ [] := by rintro rfl; contradiction
    simp [filled xs full] at emit
    obtain ⟨rfl,rfl⟩ := emit
    exact ⟨xs,seg,⟨full,walk,stop⟩,rfl,eq⟩
  · rintro ⟨xs,seg,⟨full,walk,stop⟩,rfl,eq⟩
    refine ⟨xs,t,seg,eq,walk,stop,?_⟩
    rw [Reads,streamed,textWord_eq,filled xs full]; rfl

theorem Collected.span (h : Collected stops spelling s x t) : Span s t := by
  obtain ⟨xs,_,_,_,rfl⟩ := h
  exact ⟨rfl,Nat.le_add_right ..⟩

theorem operand_iff : Reads (Frame.parseWord stops) s text t ↔ Operand stops s text t := by
  have plain : (fun (parts : Array String) w => parts.push (Frame.symbolText w)) = pushWord := rfl
  simp only [Frame.parseWord,collectWord_iff,Collected,Operand,plain,spell,Array.empty_append,render]

theorem Operand.reads (w : Operand stops s text t) : Reads (Frame.parseWord stops) s text t :=
  operand_iff.mpr w

private theorem filled (xs : List Token) (start : Bool) (h : xs ≠ [] ∨ start) :
    xs.foldl (fun _ _ => true) start = true := by
  induction xs generalizing start with
  | nil => simpa using h
  | cons t tail ih => exact ih true (.inr rfl)

/-- Lookahead finds exactly the same nonempty operand and stopping cursor
    as the spelling reader, even without a final marker. -/
theorem skipWord_iff : Reads (Frame.skipWord stops) s true t ↔ ∃ text, Reads (Frame.parseWord stops) s text t := by
  simp only [operand_iff]
  rw [Frame.skipWord,foldWord_iff]
  constructor
  · rintro ⟨xs,end_,seg,eq,walk,stop,emit⟩
    have full : xs ≠ [] := by rintro rfl; cases emit
    rw [filled xs false (.inl full)] at emit
    cases emit
    exact ⟨_,xs,seg,⟨full,walk,stop⟩,rfl,eq⟩
  · rintro ⟨_,xs,seg,⟨full,walk,done⟩,_,eq⟩
    refine ⟨xs,t,seg,eq,walk,done,?_⟩
    rw [filled xs false (.inl full)]
    rfl

theorem operand_word (live : Ended (input s)) : Operand stops s text t ↔ Word stops s text t :=
  operand_iff.symm.trans (word_iff live)

/-- Successful compound reads advance even for a cursor supplied
    without a final marker. -/
theorem progress (ok : Reads (Frame.parseWord stops) s text t) : Span s t ∧ s.pos < t.pos ∧ t = {s with pos := t.pos} := by
  obtain ⟨xs,_,⟨full,_⟩,_,rfl⟩ := operand_iff.mp ok
  have size : 0 < xs.length := by cases xs <;> first | contradiction | simp
  exact ⟨⟨rfl,Nat.le_add_right ..⟩,Nat.lt_add_of_pos_right size,rfl⟩

/-- On a template row with no later initializer operator, a label cannot
    name a typed initializer. -/
theorem initializer_forward (ts : Array Token) (h : Frame.Logical.typedInitializer? ts i = some k) :
    ts.any (·.text == ":=") (i+2) := by
  simp only [Frame.Logical.typedInitializer?, Option.bind_eq_bind, Option.bind_eq_some] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h
  next c read =>
    simp only [Option.bind_eq_some] at h
    obtain ⟨t,hitt,_,yes,_⟩ := h
    obtain ⟨_,seen⟩ := skipWord_iff.mp read
    have next := (progress seen).2.1
    obtain ⟨hit,rfl⟩ := Array.getElem?_eq_some_iff.mp hitt
    refine Array.any_iff_exists.mpr ⟨c.pos, hit, Nat.le_of_lt next, hit, ?_⟩
    simpa [guard] using yes
  next => contradiction

theorem Operand.span (h : Operand stops s x t) : Span s t := (progress h.reads).1

def TypeOperand (stops : List String) (s : Cursor) (text : String) (t : Cursor) :=
  Operand stops s text t ∧ WholeWords t.tokens s.pos t.pos ∧ Vive.Surface.Parser.typeHyphen? s t.pos text = none

theorem checkedType_iff {read : Parse String} : Reads (Frame.typeOperand read) s text t ↔
    Reads read s text t ∧ WholeWords t.tokens s.pos t.pos := by
  unfold Frame.typeOperand Vive.Surface.Parser.checkTypeWords
  simp [and_assoc]
  constructor
  · rintro ⟨value,u,read,returned⟩
    cases split : Vive.Surface.Parser.splitWord? u.tokens s.pos u.pos <;> simp [split] at returned
    obtain ⟨rfl,rfl⟩ := returned
    exact ⟨read,(splitWord_iff ..).mp split⟩
  · rintro ⟨read,whole⟩
    exact ⟨text,t,read,by simp [(splitWord_iff ..).mpr whole]⟩

theorem typeOperand_iff : Reads (Frame.namedWord stops) s text t ↔ TypeOperand stops s text t := by
  unfold Frame.namedWord TypeOperand
  simp [checkedType_iff,operand_iff,and_assoc]
  constructor
  · rintro ⟨value,u,read,whole,returned⟩
    cases h : Vive.Surface.Parser.typeHyphen? s u.pos value <;> simp [h] at returned
    obtain ⟨rfl,rfl⟩ := returned
    exact ⟨read,whole,h⟩
  · rintro ⟨read,whole,h⟩
    exact ⟨text,t,read,whole,by simp [h]⟩

theorem TypeOperand.span (h : TypeOperand stops s text t) : Span s t := h.1.span

end ViveProofs.Parser.Operands
