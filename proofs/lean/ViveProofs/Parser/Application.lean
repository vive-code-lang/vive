-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Number

/-! A name's type arguments consume a balanced prefix with a call or
    a member immediately after it. -/
namespace ViveProofs.Parser.Applications
open Vive.Surface
open Vive.Surface.Parser (applicationEnd applicationName countAfter angleDepth angleEnd splitWord? checkTypeWords)

theorem no_number (h : ¬ Grammar.Lexer.Digit none (w.toList.headD ' ')) :
    (number.value? w).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro num
  have numeral := (Grammar.Lexer.numeral_iff _).mpr ((Grammar.Lexical.integer_iff _).mp num)
  generalize w.toList = chars at numeral h
  cases numeral with
  | prefixed => exact h (by decide : Grammar.Lexer.Digit none '0')
  | decimal d =>
    cases chars with
    | nil => contradiction
    | cons => exact h d.1

def piece (w : String) : Prop := Vive.Identifier.valid (Vive.Source.memberName w) true ∨ w.front.isDigit ∨ negativeCell w ∨ w ∈ [",",".","["]

def punctuation := [".","::","+","-","*","/","%"]

def countPiece (prior w : String) (level : Nat) : Prop :=
  if level = 1 then
    if prior = "(" ∨ prior = "-" then (prior = "(" ∧ w = "-") ∨ (Vive.Surface.number.value? w).isSome
    else w = ")"
  else
  match w with
  | "]" => level = 2
  | ")" => level > 2
  | _ => Vive.Identifier.valid (Vive.Source.memberName w) true ∨ w.front.isDigit ∨ negativeCell w ∨ w ∈ punctuation ∨ w = "("

def Depth (prior w : String) (before after level : Nat) : Prop :=
  if level > 0 then countPiece prior w level ∧ before = after else
  match w with
  | "<" => after = before + 1
  | ">" => before = after + 1
  | "&" => prior ∈ ["<",","] ∧ before = after
  | "-" => (before = 0 ∨ prior ∈ ["<",","]) ∧ before = after
  | ">>" => before = after + 2
  | "(" => (before > 1 ∧ (Vive.Surface.Intrinsic.integer? prior).isSome) ∧ before = after
  | _ => piece w ∧ before = after

theorem depth_iff : angleDepth prior w before level = some after ↔ Depth prior w before after level := by
  unfold angleDepth Parser.angleWord Depth
  split
  · unfold countPiece
    by_cases sign : level = 1
    · simp [sign,or_assoc]
    simp only [beq_iff_eq,sign,if_false]
    split <;> split <;> simp_all [punctuation,or_assoc] <;> omega
  split
  · simp [eq_comm]
  · cases before <;> simp
  · split <;> simp_all
  · split <;> simp_all
  · cases before with
    | zero => simp
    | succ n => cases n <;> simp
  · split <;> simp_all
  · split <;> simp_all [piece,or_assoc]

def Follower (t : Option Token) : Prop :=
  t.map (·.text) = some "(" ∨ t.map (·.text) = some "."

/-- The last angle ends a nonempty run at its first return to depth
    zero. Every preceding step leaves a positive depth. -/
def Step (ts : Array Token) (i : p < ts.size) (d k level : Nat) : Prop :=
  Depth ts[p-1].operandName.text ts[p].operandName.text d k level ∧
    (level = 0 → ts[p].operandName.text = "(" → Parser.rangeSite ts p)

theorem angleAt_iff (i : p < ts.size) : Parser.angleAt ts p d level = some k ↔ Step ts i d k level := by
  unfold Parser.angleAt Step
  simp only [getElem!_pos ts p i, getElem!_pos ts (p-1) (by omega)]
  split <;> simp_all [depth_iff]

inductive Look (ts : Array Token) : Nat → Nat → Nat → Nat → Prop
  | close (i : p < ts.size) (step : Step ts i d 0 level)
      (after : Follower ts[p+1]?) : Look ts p d level (p+1)
  | next (i : p < ts.size) (step : Step ts i d (n+1) level)
      (rest : Look ts (p+1) (n+1) (countAfter level ts[p].operandName.text) end_) : Look ts p d level end_

private theorem follower_iff (x : Option Token) :
    x.any (fun t => t.text == "(" || t.text == ".") = true ↔ Follower x := by
  cases x <;> simp [Follower]

private theorem sound (h : angleEnd ts p d level = some stop) : Look ts p d level stop := by
  rw [angleEnd] at h
  split at h
  · rename_i i
    dsimp only at h
    split at h
    · contradiction
    · rename_i eq
      split at h
      · rename_i ok
        cases h
        exact .close i ((angleAt_iff i).mp eq) ((follower_iff _).mp ok)
      · contradiction
    · rename_i n eq
      exact .next i ((angleAt_iff i).mp eq) (sound h)
  · contradiction
termination_by ts.size - p

private theorem complete (h : Look ts p d level stop) : angleEnd ts p d level = some stop := by
  induction h with
  | close at_ step after => rw [angleEnd,dif_pos at_]; dsimp only; rw [(angleAt_iff at_).mpr step]; simp [(follower_iff _).mpr after]
  | next at_ step _ ih => rw [angleEnd,dif_pos at_]; dsimp only; rw [(angleAt_iff at_).mpr step]; exact ih

theorem angleEnd_iff : angleEnd ts p d level = some stop ↔ Look ts p d level stop := ⟨sound,complete⟩

theorem Look.extent (h : Look ts p d level stop) : p < stop ∧ stop < ts.size ∧ Follower ts[stop]? := by
  induction h with
  | @close p d dim _ _ after =>
    refine ⟨by omega, ?_, after⟩
    by_cases last : p+1 < ts.size
    · exact last
    · simp [Follower,Array.getElem?_eq_none (Nat.le_of_not_gt last)] at after
  | next _ _ _ ih => exact ⟨by omega,ih.2⟩

def slice (ts : Array Token) (start stop : Nat) := (ts.toList.drop start).take (stop - start)

/-- Each argument retains the original spelling at its source site. -/
def spellings (ts : Array Token) (start stop : Nat) :=
  (slice ts start stop).map Token.operandName

theorem spellings_sites (ts : Array Token) (start stop : Nat) :
    (spellings ts start stop).map Token.toSite = (slice ts start stop).map Token.toSite := by
  rw [spellings,List.map_map]
  apply List.map_congr_left
  intro t _
  unfold Function.comp Token.operandName
  repeat' first | split | rfl

theorem spellings_cons (ts : Array Token) (here : start < ts.size) (nonempty : start < stop) :
    spellings ts start stop = ts[start].operandName :: spellings ts (start+1) stop := by
  unfold spellings slice
  rw [List.drop_eq_getElem_cons (show start < ts.toList.length by simpa), show stop-start = (stop-(start+1))+1 by omega]
  simp

def words (ts : Array Token) (start stop : Nat) :=
  (spellings ts start stop).map (·.text)

/-- The opener touches the authored name. Generated tokens at the
    same site can share a column. No declarations affect this choice. -/
def Candidate (root : Token) (s : Cursor) (stop : Nat) :=
  (((token s).line = (spellingEnd root).1 ∧ (token s).column = (spellingEnd root).2) ∨
    (root.line = (token s).line ∧ root.column = (token s).column)) ∧
  (token s).text = "<" ∧ Look s.tokens (s.pos+1) 1 0 stop

theorem Candidate.opener (h : Candidate root s stop) (live : s.pos < s.tokens.size) :
    s.tokens[s.pos].operandName.text = "<" := by
  have raw : s.tokens[s.pos].text = "<" := by simpa [token,live] using h.2.1
  rw [operandName_self _ (by rw [raw]; decide),raw]

private theorem words_cons (here : p < ts.size) (end_ : p < stop) :
    words ts p stop = ts[p].operandName.text :: words ts (p+1) stop := by
  simp only [words,spellings_cons ts here end_,List.map_cons]

private def starts (w : String) := if w = "<" then 1 else 0
private def ends (w : String) := if w = ">" then 1 else if w = ">>" then 2 else 0

def opens (ws : List String) := (ws.map starts).sum
def closes (ws : List String) := (ws.map ends).sum

theorem noAngle (angle : x ∈ ["<",">",">>"]) : ¬countPiece prior x level := by
  simp at angle
  have no : (number.value? x).isSome = false := no_number (by
    rcases angle with rfl | rfl | rfl <;> decide +kernel)
  rcases angle with rfl | rfl | rfl <;> by_cases h : level = 1 <;>
    simp [countPiece,h,no] <;> decide +kernel

private theorem Depth.counts (step : Depth prior w n k level) : n + starts w = k + ends w := by
  unfold Depth at step
  split at step
  · obtain ⟨ok,same⟩ := step
    have ne (t : String) (excluded : ¬countPiece prior t level) : w ≠ t := fun eq => excluded (eq ▸ ok)
    simp [starts,ends,same,ne "<" (noAngle (by simp)),
      ne ">" (noAngle (by simp)),ne ">>" (noAngle (by simp))]
  split at step <;> simp_all [starts,ends]

@[simp] private theorem opens_cons : opens (w :: ws) = starts w + opens ws := rfl
@[simp] private theorem closes_cons : closes (w :: ws) = ends w + closes ws := rfl

private theorem Look.balance (h : Look ts p depth level stop) :
    depth + opens (words ts p stop) = closes (words ts p stop) := by
  induction h with
  | close here step _ =>
    rw [words_cons here (by omega)]
    simpa [words,spellings,slice,opens,closes] using step.1.counts
  | next here step rest ih =>
    have more := rest.extent.1
    rw [words_cons here (by omega),opens_cons,closes_cons]
    have eq := step.1.counts
    omega

private theorem Look.before (h : Look ts p depth level stop) (positive : depth > 0) (left : p ≤ i) (right : i < stop) :
    closes (words ts p i) < depth + opens (words ts p i) := by
  induction h with
  | @close p d dim here step _ =>
    have eq : p = i := by omega
    subst i
    simpa [words,spellings,slice,opens,closes]
  | @next p d n dim stop here step rest ih =>
    by_cases same : p = i
    · subst i
      simpa [words,spellings,slice,opens,closes]
    rw [words_cons here (by omega),opens_cons,closes_cons]
    have eq := step.1.counts
    have more := ih (by omega) (by omega) right
    omega

/-- The type argument slice balances exactly. Every nonempty proper
    prefix has more openers than closers, counting a double closer twice. -/
theorem Candidate.balanced (h : Candidate root s stop) :
    opens (words s.tokens s.pos stop) = closes (words s.tokens s.pos stop) ∧
      ∀ i, s.pos < i → i < stop → closes (words s.tokens s.pos i) < opens (words s.tokens s.pos i) := by
  have tail := h.2.2
  have extent := tail.extent
  have pos : s.pos < s.tokens.size := by omega
  have eq := h.opener pos
  constructor
  · rw [words_cons pos (by omega),eq,opens_cons,closes_cons]
    simpa [starts,ends] using tail.balance
  · intro i before after
    rw [words_cons pos before,eq,opens_cons,closes_cons]
    simpa [starts,ends] using tail.before (by decide) before after

theorem Candidate.extent (h : Candidate root s stop) :
    s.pos < stop ∧ stop < s.tokens.size ∧ Follower s.tokens[stop]? := by
  obtain ⟨a,b,c⟩ := h.2.2.extent
  exact ⟨by omega,b,c⟩

def suffixAt (s : Cursor) (stop : Nat) :=
  typeArguments s.typeName? ((s.tokens.toList.drop s.pos).take (stop-s.pos))

def nameAt (root : Token) (suffix : String) :=
  let key := root.callKey
  {key with text := key.text ++ suffix}

/-- Only a captured specialization can change the key. Its type names
    all come from the token that supplied it, and binding preserves its role. -/
theorem boundKey_source {root key : Token} (bound : root.boundKey resolve? = .ok key) :
    key = root.callKey ∨
    ∃ scope text, resolve? = some scope ∧ root.callKey.text.back = '>' ∧
      capturedName scope root root.callKey.text = .ok text ∧ key = {root.callKey with text} := by
  cases resolve? with
  | none => exact .inl (Except.ok.inj bound).symm
  | some scope =>
    by_cases applied : root.callKey.text.back = '>'
    · cases spelling : capturedName scope root root.callKey.text <;>
        simp [Token.boundKey,applied,spelling,Functor.map,Except.map] at bound
      exact .inr ⟨scope,_,rfl,applied,spelling,bound.symm⟩
    · simp [Token.boundKey,applied] at bound
      exact .inl (Except.ok.inj bound).symm

def plainName (root : Token) (s : Cursor) :=
  if (token s).text == "(" then root.boundKey s.typeName? else .ok root.receiverName

/-- A call uses its authored name and explicit type arguments. A place
    keeps its slot identity and leaves any following infix operator unread. -/
inductive Applied (root : Token) (s : Cursor) : Token → Cursor → Prop
  | same (absent : ¬∃ stop, Candidate root s stop) (bound : plainName root s = .ok key) : Applied root s key s
  | typed (args : Candidate root s stop) (whole : WholeWords s.tokens s.pos stop)
      (bound : suffixAt s stop = .ok suffix) :
      Applied root s (nameAt root suffix) {s with pos := stop}

theorem find_iff : applicationEnd s.tokens s.pos root (token s) = some stop ↔ Candidate root s stop := by
  unfold Candidate applicationEnd Vive.Surface.Parser.applicationStart Token.insertedBefore
  rw [atEnd_eq]
  split
  · rename_i hit
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
    simp [hit.1,hit.2,angleEnd_iff]
  · rename_i miss
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at miss
    exact iff_of_false (by simp) (fun h => miss ⟨h.2.1,h.1⟩)

theorem application_step :
    applicationName root s =
      match applicationEnd s.tokens s.pos root (token s) with
      | none => typeSpelling (plainName root s) s
      | some stop =>
        match splitWord? s.tokens s.pos stop with
        | none =>
          match suffixAt s stop with
          | .ok suffix => .ok (nameAt root suffix) {s with pos := stop}
          | .error e => syntaxError e.token e.message s
        | some t => syntaxError t "keep the name or integer together, or insert a comma or operator" s := by
  simp only [applicationName,bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,peek_eq,plainName]
  cases hit : applicationEnd s.tokens s.pos root (token s)
  · rfl
  · rename_i pos
    cases gap : splitWord? s.tokens s.pos pos
    · cases bound : suffixAt s pos <;> unfold suffixAt at bound <;>
        simp [nameAt,suffixAt,typeSpelling,Array.toList_extract,List.extract,checkTypeWords,gap,bound] <;> rfl
    · simp [checkTypeWords,gap]; rfl

theorem application_iff : Reads (applicationName root) s name t ↔ Applied root s name t := by
  unfold Reads
  rw [application_step]
  constructor
  · cases hit : applicationEnd s.tokens s.pos root (token s) with
    | none =>
      intro eq
      obtain ⟨bound,rfl⟩ := reads_typeSpelling.mp eq
      exact .same (by rintro ⟨stop,h⟩; rw [find_iff.mpr h] at hit; contradiction) bound
    | some stop =>
      dsimp only
      cases gap : splitWord? s.tokens s.pos stop
      · cases bound : suffixAt s stop
        · intro eq; contradiction
        · intro eq
          cases eq
          exact .typed (find_iff.mp hit) ((splitWord_iff ..).mp gap) bound
      · intro eq
        contradiction
  · intro form
    cases form with
    | same no bound =>
      cases hit : applicationEnd s.tokens s.pos root (token s) with
      | none => exact reads_typeSpelling.mpr ⟨bound,rfl⟩
      | some stop => exact (no ⟨stop,find_iff.mp hit⟩).elim
    | typed h whole bound => simp only [find_iff.mpr h,(splitWord_iff ..).mpr whole,bound]

theorem Applied.span (h : Applied root s n t) : Span s t := by
  cases h with
  | same _ _ => exact .refl
  | @typed stop _ args _ _ =>
    have pos := args.2.2.extent.1
    exact ⟨rfl,show s.pos ≤ stop by omega⟩

end ViveProofs.Parser.Applications
