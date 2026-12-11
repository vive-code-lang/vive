-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Shapes
import ViveProofs.Parser.TypeSyntax

/-! A constant is a byte, number, or a possibly qualified symbol.
    Static rows can also contain individual infix operators.
    A dotted segment is a nonreserved identifier. At either end
    of a code reference any valid symbol spelling is allowed. -/
namespace ViveProofs.Parser.Family
open Vive.Surface (reserved validName)
open Grammar (Rule)
open Grammar.Rule (ref literal many optional)

namespace Form

private theorem name (valid : Schema g) (id : Vive.Identifier.valid (token s).text) : Syntax g word s (advance s) := by
  by_cases kw : reserved (token s).text
  · have form : Syntax g (ref "reserved-word") s (advance s) :=
      ⟨rfl,_,.next .nil,(valid.keywords.reserved_iff _).mpr kw⟩
    exact form.grant (valid.cells _ _ (by simp [values]))
  · have form : Syntax g ident s (advance s) := Syntax.ident (by simp [validName,id,kw])
    exact form.grant (valid.cells _ _ (by simp [values]))

private theorem keySyntax (h : IndexKey s v t) (valid : Schema g) (src : Input s) : Syntax g indexKey s t := by
  simp only [IndexKey] at h
  split at h
  · rename_i colon
    obtain ⟨family,second,member,_,rfl⟩ := h
    have suffix := (Syntax.literal colon).seq ((Syntax.literal second).seq (name valid member))
    have label := (name valid family).seq (suffix.grant (valid.cells "relative-code" _ (by simp [values])))
    have full := label.grant (valid.cells "code-value" _ (by simp [values]))
    exact (full.grant (valid.cells "code-number" _ (by simp [values]))).right
  · obtain ⟨id | n,_,rfl⟩ := h
    · exact (name valid ((src.at_ rfl).name id)).left
    · have int : Syntax g (.token "INT") s (advance s) := Syntax.lexical n
      exact (int.grant (valid.cells "code-number" _ (by simp [values]))).right

private theorem indexSyntax (h : Index s v t) (valid : Schema g) (src : Input s) :
    ∃ u, Syntax g (optional (literal "@")) s u ∧ Syntax g indexKey u t := by
  unfold Index at h
  split at h
  · rename_i mark
    obtain ⟨_,k,_⟩ := h
    exact ⟨_,(Syntax.literal mark).present,keySyntax k valid src.advance⟩
  · exact ⟨_,.absent,keySyntax h valid src⟩

private theorem selections (h : Indices bare stem s v t) (valid : Schema g) (input : Input s) :
    Syntax g (many selection) s t := by
  induction h with
  | done last =>
    simp [IndexStep] at last
    obtain ⟨_,_,rfl⟩ := last
    exact .none
  | more next _ ih =>
    simp [IndexStep,OpenIndex] at next
    obtain ⟨⟨_,mark⟩,_,_,index,close,_,fields,_⟩ := next
    obtain ⟨_,address,pos⟩ := indexSyntax index valid input.advance
    have start := (input.advance.span index.span).advance
    exact ((Syntax.literal mark).seq (address.seq (pos.seq ((Syntax.literal close).seq
      (fields.grammar start.plain))))).more (ih (start.span fields.span))

private theorem reference (valid : Schema g) (input : Input u) (stem : Syntax g symbol s u) (q : Qualified bare key u v t) :
    Syntax g (ref "family-symbol") s t := by
  unfold Qualified at q
  split at q
  next mark =>
    obtain ⟨colon,member,_,fields,_⟩ := q
    have suffix := fields.grammar (g:=g) input.plain.advance.advance.advance
    rcases member with star | id
    · have form := stem.seq ((Syntax.literal mark).seq ((Syntax.literal colon).seq ((Syntax.literal star).seq suffix)))
      exact form.grant (valid.cells _ (qualified (literal "*")) (by simp [values]))
    · have form := stem.seq ((Syntax.literal mark).seq ((Syntax.literal colon).seq ((name valid id).seq suffix)))
      exact form.grant (valid.cells _ (qualified word) (by simp [values]))
  next =>
    exact (stem.seq (selections q valid input)).grant (valid.cells _ _ (by simp [values]))

theorem value (valid : Schema g) (input : Input s) (h : Value s v t bare) : Syntax g cell s t := by
  have atom := input.at_ (t:=s) rfl
  simp only [Value] at h
  split at h
  · rw [←h.2.2]
    exact (Syntax.lexical (atom.bytes h.1)).grant (valid.cells _ _ (by simp [values]))
  split at h
  next id =>
    obtain ⟨xs,u,fields,member⟩ := h
    simp [Vive.Surface.Frame.Family.placeCell,atom.separate] at id
    have key := (name valid (atom.name (by simp [Vive.Surface.Frame.Family.indexSymbol,id]))).seq (fields.grammar input.plain.advance)
    exact (reference valid (input.advance.span fields.span) key member).grant (valid.cells _ _ (by simp [values]))
  next =>
    rw [←h.2.2]
    rcases atom.number h.1 with n | f
    · exact (Syntax.lexical n).grant (valid.cells _ _ (by simp [values]))
    · exact (Syntax.lexical f).grant (valid.cells _ _ (by simp [values]))

theorem rowValue (valid : Schema g) (src : Input s) (h : RowValue s v t) : Syntax g rowCell s t := by
  unfold RowValue at h
  split at h
  · exact (value valid src h).grant (valid.forms _ _ (by simp [named]))
  · rename_i active
    rw [src.ranked.at] at active
    rw [←h.2.2]
    have ops : Grammar.Supplies g ValueShapes.operators := fun n r mem => valid.forms n r (by simp [named,mem])
    have op : Syntax g (ref "infix-op") s (advance s) :=
      (Syntax.literal rfl).grant (ValueShapes.infix_grant ops (Nat.pos_of_ne_zero active))
    exact op.grant (valid.forms _ _ (by simp [named]))

theorem series {P : Reading String}
    (render : ∀ {s w t}, Input s → P s w t → Syntax g rule s t)
    (step : ∀ {s w t}, P s w t → Span s t ∧ s.pos < t.pos)
    (input : Input s) (h : Series P (Probe true ",") s xs t) :
    ∃ u, Syntax g rule s u ∧ Syntax g (many (.seq (literal ",") rule)) u t := by
  induction h with
  | last one end_ =>
    unfold Probe at end_
    split at end_
    · cases end_.1
    · rw [←end_.2]; exact ⟨_,render input one,.none⟩
  | next one more _ ih =>
    unfold Probe at more
    split at more
    next mark =>
      obtain ⟨_,rfl⟩ := more
      simp only [Bool.true_and,beq_iff_eq] at mark
      obtain ⟨_,first,rest⟩ := ih (input.span (step one).1).advance
      exact ⟨_,render input one,((Syntax.literal mark).seq first).more rest⟩
    next => cases more.1

private theorem plainRow (valid : Schema g) (src : Input s) (xs : Series RowValue MoreCells s words_ t) :
    ∃ u, Syntax g rowCell s u ∧ Syntax g (many rowCell) u t := by
  induction xs with
  | last one end_ =>
    rw [←end_.2]
    exact ⟨_,rowValue valid src one,.none⟩
  | next one more _ ih =>
    obtain ⟨_,rfl⟩ := more
    obtain ⟨_,first,tail⟩ := ih (src.span one.span.1)
    exact ⟨_,rowValue valid src one,first.more tail⟩

private theorem argumentRow (valid : Schema g) (src : Input s) (h : ArgumentRow s v t) :
    Syntax g item s t := by
  unfold ArgumentRow at h
  split at h
  next op =>
    rw [Grouped,if_pos op] at h
    split at h
    next empty => exact False.elim ((by decide : "(" ≠ "[") empty.1)
    · obtain ⟨_,_,xs,close,_,rfl⟩ := h
      obtain ⟨_,first,tail⟩ := series (rowValue valid) RowValue.span src.advance xs
      exact ((Syntax.literal op).seq ((first.seq tail).seq (Syntax.literal close))).grant
        (valid.forms _ (paren (sequence rowCell)) (by simp [named]))
  next =>
    obtain ⟨_,xs,_⟩ := h
    obtain ⟨_,first,tail⟩ := plainRow valid src xs
    exact (first.seq tail).grant (valid.forms _ (adjacentItems rowCell) (by simp [named]))

open Grammar.Lexical
open Vive.Surface (Cursor Token)
open Layout.Template (Joined Starts Follows Hole Part)

private def point (ts : Array Token) (i : Nat) : Cursor := { path := "", tokens := ts, pos := i }

private theorem point_eq (fit : i < ts.size) : token (point ts i) = ts[i]! := by
  simp [point,token,getElem!_pos ts i fit,fit]

private theorem physical (h : Vive.Identifier.valid t.text) : vocabulary.token "CORE-NAME" t := by
  rw [core_name_iff]
  left
  have full := (Grammar.Lexical.name_iff _).mp h
  unfold Grammar.Lexical.Name at *
  split at full <;> simp_all [Subsequent]
  exact fun a hx => ((full.2 a hx).imp_right Or.inl)

private theorem piece (t : Token) (letters : t.text.toSubstring.all Vive.Surface.Frame.Template.nameChar)
    (ok : Vive.Surface.Frame.DeclarationFamily.namePiece t) :
    Vive.Identifier.valid t.text ∨ vocabulary.token "INT" t := by
  unfold Vive.Surface.Frame.DeclarationFamily.namePiece at ok
  split at ok
  · exact .inr ok
  left
  rename_i nondigit
  generalize t.text = text at *
  rcases text with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  have h : Text.Suffix (String.mk (c::cs)) 0 (c::cs) := Text.Suffix.start _
  have cs' : ∀ a ∈ c :: cs, Subsequent a false := by
    have allowed := h.all Vive.Surface.Frame.Template.nameChar
    simp only [Substring.all,Substring.any,Bool.not_eq_true'] at letters
    intro a at_
    exact (subsequent_iff a false).mp (by simpa [Vive.Surface.Frame.Template.nameChar] using allowed.mp letters a at_)
  apply (Grammar.Lexical.name_iff _).mpr
  refine ⟨?_,fun a mem => cs' a (.tail c mem)⟩
  have first := cs' c (.head cs)
  rw [show (String.mk (c::cs)).front = c from h.char] at nondigit
  simpa [Subsequent,Char.isDigit] using first.resolve_right (by simpa [Char.isDigit] using nondigit)

private theorem mark (h : Hole ts i) : Syntax g hole (point ts i) (point ts (i+3)) := by
  have bound := h.bound
  have open_ : Syntax g (literal "{") (point ts i) (point ts (i+1)) :=
    Syntax.literal (by rw [point_eq (by omega)]; exact h.left)
  have id : Syntax g (.token "CORE-NAME") (point ts (i+1)) (point ts (i+2)) :=
    Syntax.lexical (by rw [point_eq (by omega)]; exact physical h.named)
  have close : Syntax g (literal "}") (point ts (i+2)) (point ts (i+3)) :=
    Syntax.literal (by rw [point_eq (by omega)]; exact h.right)
  exact open_.seq (id.seq close)

private theorem tailItem (valid : Schema g) (f : Follows ts i) (x : Part ts i j)
    (ok : Vive.Surface.Frame.DeclarationFamily.namePiece ts[i]!) :
    Syntax g suffix (point ts i) (point ts j) := by
  cases x with
  | hole h => exact (mark h).right.right
  | one fit no =>
    rcases piece _ (f.2.resolve_left no) ok with id | number
    · exact (name valid (by rw [point_eq fit]; exact id)).left
    · exact (Syntax.lexical (by rw [point_eq fit]; exact number)).left.right

private theorem tailItems (valid : Schema g) (j : Joined ts i end_)
    (continuation : Follows ts i) (pieces : ts.all Vive.Surface.Frame.DeclarationFamily.namePiece lo end_) (lower : lo ≤ i) :
    Syntax g (many suffix) (point ts i) (point ts end_) := by
  have fit := continuation.live
  have progress := j.bounds
  have ok : Vive.Surface.Frame.DeclarationFamily.namePiece ts[i]! := by
    simpa [getElem!_pos ts i fit] using Array.all_iff_forall.mp pieces i fit ⟨lower,progress.1⟩
  cases j with
  | last item _ => exact (tailItem valid continuation item ok).single
  | more item more rest =>
    have bounds := item.bounds
    exact (tailItem valid continuation item ok).more (tailItems valid rest more pieces (by omega))
termination_by end_-i
decreasing_by have := item.bounds; omega

private theorem markedItems (valid : Schema g) (j : Joined ts i end_) (head : Hole ts i)
    (pieces : ts.all Vive.Surface.Frame.DeclarationFamily.namePiece lo end_) (lower : lo ≤ i) :
    Syntax g (.seq hole (many suffix)) (point ts i) (point ts end_) := by
  cases j with
  | last item _ =>
    cases item with
    | one _ no => contradiction
    | hole h => exact (mark h).seq .none
  | more item follows rest =>
    cases item with
    | one _ no => contradiction
    | hole h => exact (mark h).seq (tailItems valid rest follows pieces (by omega))

private theorem composedPart (valid : Schema g) (src : Atom (token (point ts i))) (p : NamePart ts i j text) :
    Syntax g word (point ts i) (point ts j) ∨ Syntax g (ref "family-name") (point ts i) (point ts j) := by
  cases p with
  | plain fit h => exact .inl (name valid (by rw [point_eq fit]; exact h))
  | joined start joined pieces =>
    right
    apply Syntax.grant _ (valid.cells _ templateName (by simp [values]))
    rcases start with h | ⟨touch,h,id⟩
    · exact Syntax.absent.seq (markedItems valid joined h pieces (by omega))
    cases joined with
    | last item no =>
      cases item with
      | one _ _ => exact (no ⟨touch,.inl h⟩).elim
      | hole first => exact Syntax.absent.seq ((mark first).seq .none)
    | more item follows rest =>
      cases item with
      | one fit _ =>
        have first := name valid (src.name (by simp [Vive.Surface.Frame.Family.indexSymbol,point_eq fit,id]))
        exact first.present.seq (markedItems (i:=i+1) valid rest h pieces (by omega))
      | hole first => exact Syntax.absent.seq ((mark first).seq (tailItems valid rest follows pieces (by omega)))

private theorem parts_ (valid : Schema g) (src : Atom (token (point ts i))) (p : NamePart ts i j text) :
    Syntax g parts (point ts i) (point ts j) :=
  ((composedPart valid src p).elim Syntax.left Syntax.right).seq .none

private theorem nameArgument (valid : Schema g) (src : ∀ i, Atom (token (point ts i))) (p : Composed ts i j text)
    (fields : Syntax g (many (.seq (literal ".") ident)) (point ts j) t) :
    Syntax g (ref "family-symbol") (point ts i) t := by
  cases p with
  | single first =>
    have head : Syntax g parts _ _ := ((composedPart valid (src _) first).elim Syntax.left Syntax.right).seq fields
    exact (head.seq .none).grant (valid.cells _ (.seq parts (many selection)) (by simp [values]))
  | @qualified mid a _ b head m c member =>
    have bound := member.bounds
    have lhs := parts_ valid (src _) head
    have colon : Syntax g (literal ":") (point ts mid) (point ts (mid+1)) :=
      Syntax.literal (by rw [point_eq (by omega)]; exact m)
    have next : Syntax g (literal ":") (point ts (mid+1)) (point ts (mid+2)) :=
      Syntax.literal (by rw [point_eq (by omega)]; exact c)
    apply Syntax.grant _ (valid.cells _ composedCode (by simp [values]))
    exact lhs.seq (colon.seq (next.seq (((composedPart valid (src _) member).elim Syntax.left (fun h => h.left.right)).seq fields)))

private theorem syntactic (valid : Schema g) (src : Input s) (h : Argument bare s v t) :
    Syntax g actual s t := by
  unfold Argument at h
  split at h
  · rename_i j w joined
    obtain ⟨_,suffix,_⟩ := h
    have moved : Span s {s with pos := j} := ⟨rfl,Nat.le_of_lt (composed joined).progress⟩
    have more := suffix.grammar (g:=g) (src.span moved).plain
    have raw := nameArgument valid (fun _ => src.at_ rfl) (composed joined) (t:=t) (more.focus rfl rfl rfl rfl)
    have parsed := raw.grant (valid.cells "family-constant" (ref "family-symbol") (by simp [values]))
    exact (parsed.grant (valid.forms _ cell (by simp [named]))).focus rfl rfl rfl rfl
  unfold Grouped at h
  split at h
  next op =>
    apply Syntax.grant _ (valid.forms "template-argument" pack (by simp [named]))
    split at h
    next end_ =>
      rw [←h.2]
      exact (Syntax.literal op).seq (Syntax.absent.seq (Syntax.literal end_.2))
    next =>
      obtain ⟨_,_,xs,close,_,rfl⟩ := h
      obtain ⟨_,first,tail⟩ := series (argumentRow valid) ArgumentRow.span src.advance xs
      exact (Syntax.literal op).seq ((first.seq tail).present.seq (Syntax.literal close))
  next => exact (value valid src h).grant (valid.forms _ cell (by simp [named]))

private theorem later {P : Reading String}
    (render : ∀ {s w t}, Input s → P s w t → Syntax g rule s t)
    (step : ∀ {s w t}, P s w t → Span s t ∧ s.pos < t.pos)
    (input : Input s) (h : Entries P flag s xs t) (yes : flag = true) :
    Syntax g (many (.seq (literal ",") rule)) s t := by
  induction h with
  | nil => exact .none
  | cons mark x _ ih =>
    rw [yes] at mark
    obtain ⟨comma,rfl⟩ := mark
    exact ((Syntax.literal comma).seq (render input.advance x)).more (ih (input.advance.span (step x).1) rfl)

theorem filled (valid : Schema g) (input : Input s) (h : Cells false s xs t) (nonempty : xs ≠ []) :
    Syntax g (sequence rowCell) s t := by
  cases h with
  | nil => contradiction
  | cons mark x rest =>
    cases mark
    exact (rowValue valid input x).seq (later (rowValue valid) RowValue.span (input.span x.span.1) rest rfl)

private theorem tokenPart (valid : Schema g) (word_ : Declared.Part (token s).text) : Syntax g inputPart s (advance s) := by
  have h : Syntax g fragmentToken s (advance s) := by
    apply Syntax.lexical
    obtain ⟨last,first⟩ := word_
    unfold Vive.Surface.Frame.DeclarationFamily.partner? at first
    split at first <;> try contradiction
    simp_all [Grammar.Lexical.vocabulary,Grammar.Lexical.fragmentWord,Vive.Surface.Frame.DeclarationFamily.lastPart]
  exact h.grant (valid.forms _ _ (by simp [named]))

private theorem enclosed (valid : Schema g)
    (end_ : Vive.Surface.Frame.DeclarationFamily.partner? (token s).text = some (token u).text)
    (inside : Syntax g (many inputPart) (advance s) u) : Syntax g inputPart s (advance u) := by
  unfold Vive.Surface.Frame.DeclarationFamily.partner? at end_
  split at end_ <;> try contradiction
  all_goals
    rename_i left
    exact ((Syntax.literal left).seq (inside.seq (Syntax.literal (Option.some.inj end_).symm))).grant
      (valid.forms _ _ (by simp [named,brackets]))

private theorem trail (valid : Schema g) (h : Declared.Run s t) : Syntax g (many inputPart) s t := by
  induction h with
  | stop => exact .none
  | next word_ _ ih => exact (tokenPart valid word_).more ih
  | group pair _ _ a b => exact (enclosed valid pair a).more b

private theorem captured (valid : Schema g) (h : Declared.Capture b s t) : Syntax g (ref "fragment-input") s t := by
  have moved := h.progress.2
  have items : Syntax g (adjacentItems inputPart) s t := by
    cases h.run with
    | stop => omega
    | next one rest => exact (tokenPart valid one).seq (trail valid rest)
    | group pair a b => exact (enclosed valid pair (trail valid a)).seq (trail valid b)
  exact items.grant (valid.forms _ _ (by simp [named]))

theorem textual (valid : Schema g) (src : Input s)
    (read : Declared.Textual bare s text t) : Syntax g actual s t := by
  unfold Declared.Textual at read
  split at read
  · rename_i left
    obtain ⟨u,inner,right,rfl,_⟩ := read
    have pair := enclosed valid (s:=s) (u:=u)
      (by simp [left,right,Vive.Surface.Frame.DeclarationFamily.partner?]) (trail valid inner.run)
    have item : Syntax g (ref "fragment-input") s (advance u) :=
      (pair.seq (Syntax.none (a:=inputPart))).grant (valid.forms _ _ (by simp [named,adjacentItems]))
    exact item.grant (valid.forms _ _ (by simp [named]))
  · exact syntactic valid src read

private theorem argument (valid : Schema g) (src : Input s)
    (h : Declared.Selected f bare s x t) : Syntax g actual s t := by
  have read := h.1
  unfold Declared.Spelling at read
  split at read
  · exact (captured valid read.1).grant (valid.forms _ _ (by simp [named]))
  · exact textual valid src read

private theorem extra (valid : Schema g) (src : Input s)
    (xs : Declared.Chosen true flag params s vs t) (yes : flag = true) :
    Syntax g (many (.seq (literal ",") actual)) s t := by
  induction xs with
  | nil => exact .none
  | cons mark v _ ih =>
    rw [yes] at mark
    obtain ⟨sym,rfl⟩ := mark
    exact ((Syntax.literal sym).seq (argument valid src.advance v)).more (ih (src.advance.span v.progress.1) rfl)

theorem actuals (valid : Schema g) (input : Input s) (h : Declared.Chosen true false fs s xs t) :
    Syntax g (optional (sequence actual)) s t := by
  cases h with
  | nil => exact .absent
  | cons mark x rest =>
    cases mark
    exact ((argument valid input x).seq (extra valid (input.span x.progress.1) rest rfl)).present

private theorem plainCells (valid : Schema g) (input : Input s) (h : Declared.Chosen false flag fs s xs t)
    (no : flag = false) : Syntax g (many actual) s t := by
  induction h with
  | nil => exact .none
  | cons mark x _ ih =>
    rw [no] at mark
    cases mark
    exact (argument valid input x).more (ih (input.span x.progress.1) rfl)

theorem plain_actuals (valid : Schema g) (input : Input s) (h : Declared.Chosen false false fs s xs t) :
    Syntax g (many actual) s t := plainCells valid input h rfl

end Form

end ViveProofs.Parser.Family
