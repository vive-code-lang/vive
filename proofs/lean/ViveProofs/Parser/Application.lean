-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Cursor

/-! Tentative type arguments on a logical callee. Each closing angle
    requires an outstanding opener. The first balanced prefix must
    lead directly to an argument list before the cursor can advance. -/
namespace ViveProofs.Parser.Applications
open Vive.Surface
open Vive.Surface.Parser (applicationName angleDepth angleEnd splitNumber? checkNumerals)

def piece (w : String) : Prop := Vive.Identifier.valid w ∨ w.front.isDigit ∨ w ∈ [",",".","-","["]

def punctuation := [".",":","+","-","*","/","%"]

def countPiece (w : String) : Prop :=
  Vive.Identifier.valid w ∨ w.front.isDigit ∨ w ∈ punctuation ++ ["]"]

def Depth (prior w : String) (before after : Nat) (inCount : Bool) : Prop :=
  if inCount then countPiece w ∧ before = after else
  match w with
  | "<" => after = before + 1
  | ">" => before = after + 1
  | "&" => prior ∈ ["<",","] ∧ before = after
  | ">>" => before = after + 2
  | _ => piece w ∧ before = after

theorem depth_iff : angleDepth prior w before inCount = some after ↔ Depth prior w before after inCount := by
  unfold angleDepth Depth
  split
  · split <;> simp_all [countPiece,punctuation,or_assoc]
  split
  · simp [eq_comm]
  · cases before <;> simp
  · split <;> simp_all
  · cases before with
    | zero => simp
    | succ n => cases n <;> simp
  · split <;> simp_all [piece,or_assoc]

/-- The last angle ends a nonempty run at its first return to depth
    zero. Every preceding step leaves a positive depth. -/
inductive Look (ts : Array Token) : Nat → Nat → Bool → Nat → Prop
  | close (i : p < ts.size) (step : Depth ts[p-1].text ts[p].text d 0 inCount)
      (call : ts[p+1]?.map (·.text) = some "(") : Look ts p d inCount (p+1)
  | next (i : p < ts.size) (step : Depth ts[p-1].text ts[p].text d (n+1) inCount)
      (rest : Look ts (p+1) (n+1) (if inCount then ts[p].text != "]" else ts[p].text == "[") end_) : Look ts p d inCount end_

private theorem call_iff (x : Option Token) :
    x.any (·.text == "(") = true ↔ x.map (·.text) = some "(" := by cases x <;> simp

private theorem sound (h : angleEnd ts p d inCount = some stop) : Look ts p d inCount stop := by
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
        exact .close i (depth_iff.mp eq) ((call_iff _).mp ok)
      · contradiction
    · rename_i n eq
      exact .next i (depth_iff.mp eq) (sound h)
  · contradiction
termination_by ts.size - p

private theorem complete (h : Look ts p d inCount stop) : angleEnd ts p d inCount = some stop := by
  induction h with
  | close at_ step call => rw [angleEnd,dif_pos at_]; dsimp only; rw [depth_iff.mpr step]; simp [(call_iff _).mpr call]
  | next at_ step _ ih => rw [angleEnd,dif_pos at_]; dsimp only; rw [depth_iff.mpr step]; exact ih

theorem angleEnd_iff : angleEnd ts p d inCount = some stop ↔ Look ts p d inCount stop := ⟨sound,complete⟩

theorem Look.extent (h : Look ts p d inCount stop) : p < stop ∧ stop < ts.size ∧ ts[stop]?.map (·.text) = some "(" := by
  induction h with
  | @close p d dim _ _ call =>
    refine ⟨by omega, ?_, call⟩
    by_cases last : p+1 < ts.size
    · exact last
    · simp [Array.getElem?_eq_none (Nat.le_of_not_gt last)] at call
  | next _ _ _ ih => exact ⟨by omega,ih.2⟩

def words (ts : Array Token) (start stop : Nat) : List String :=
  ((ts.toList.drop start).take (stop-start)).map (·.text)

def Candidate (s : Cursor) (stop : Nat) :=
  s.logicalFrame = true ∧ (token s).text = "<" ∧ Look s.tokens (s.pos+1) 1 false stop ∧
    ((s.tokens[stop+1]?.any (·.text == ")") ∨ "," ∉ words s.tokens s.pos stop) ∨ ¬s.indexesValue stop)

private theorem words_cons (here : p < ts.size) (end_ : p < stop) :
    words ts p stop = ts[p].text :: words ts (p+1) stop := by
  unfold words
  rw [List.drop_eq_getElem_cons (show p < ts.toList.length by simpa), show stop-p = (stop-(p+1))+1 by omega]
  simp

private def starts (w : String) := if w = "<" then 1 else 0
private def ends (w : String) := if w = ">" then 1 else if w = ">>" then 2 else 0

def opens (ws : List String) := (ws.map starts).sum
def closes (ws : List String) := (ws.map ends).sum

private theorem Depth.counts (step : Depth prior w n k inCount) : n + starts w = k + ends w := by
  unfold Depth at step
  split at step
  · obtain ⟨ok,same⟩ := step
    have ne (t : String) (excluded : ¬countPiece t) : w ≠ t := fun eq => excluded (eq ▸ ok)
    simp [starts,ends,same,ne "<" (by unfold countPiece; decide +kernel),
      ne ">" (by unfold countPiece; decide +kernel),ne ">>" (by unfold countPiece; decide +kernel)]
  split at step <;> simp_all [starts,ends]

@[simp] private theorem opens_cons : opens (w :: ws) = starts w + opens ws := rfl
@[simp] private theorem closes_cons : closes (w :: ws) = ends w + closes ws := rfl

private theorem Look.balance (h : Look ts p depth inCount stop) :
    depth + opens (words ts p stop) = closes (words ts p stop) := by
  induction h with
  | close here step _ =>
    rw [words_cons here (by omega)]
    simpa [words,opens,closes] using step.counts
  | next here step rest ih =>
    have more := rest.extent.1
    rw [words_cons here (by omega),opens_cons,closes_cons]
    have eq := step.counts
    omega

private theorem Look.before (h : Look ts p depth inCount stop) (positive : depth > 0) (left : p ≤ i) (right : i < stop) :
    closes (words ts p i) < depth + opens (words ts p i) := by
  induction h with
  | @close p d dim here step _ =>
    have eq : p = i := by omega
    subst i
    simpa [words,opens,closes]
  | @next p d n dim stop here step rest ih =>
    by_cases same : p = i
    · subst i
      simpa [words,opens,closes]
    rw [words_cons here (by omega),opens_cons,closes_cons]
    have eq := step.counts
    have more := ih (by omega) (by omega) right
    omega

/-- The type argument slice balances exactly. Every nonempty proper
    prefix has more openers than closers, counting a double closer twice. -/
theorem Candidate.balanced (h : Candidate s stop) :
    opens (words s.tokens s.pos stop) = closes (words s.tokens s.pos stop) ∧
      ∀ i, s.pos < i → i < stop → closes (words s.tokens s.pos i) < opens (words s.tokens s.pos i) := by
  obtain ⟨_,start,tail,_⟩ := h
  have extent := tail.extent
  have pos : s.pos < s.tokens.size := by omega
  have eq : s.tokens[s.pos].text = "<" := by simpa [token,pos] using start
  constructor
  · rw [words_cons pos (by omega),eq,opens_cons,closes_cons]
    simpa [starts,ends] using tail.balance
  · intro i before after
    rw [words_cons pos before,eq,opens_cons,closes_cons]
    simpa [starts,ends] using tail.before (by decide) before after

theorem Candidate.call (h : Candidate s stop) :
    s.pos < stop ∧ stop < s.tokens.size ∧ s.tokens[stop]?.map (·.text) = some "(" := by
  obtain ⟨a,b,c⟩ := h.2.2.1.extent
  exact ⟨by omega,b,c⟩

def nameAt (root : Token) (s : Cursor) (stop : Nat) :=
  let args := (s.tokens.toList.drop s.pos).take (stop-s.pos)
  let suffix := match s.typeName? with
    | some resolve => Vive.Surface.bindTypeNames resolve args
    | none => String.join (args.map (·.callee.text))
  {root.unquoted.callee with text := root.unquoted.callee.text ++ suffix}

def plainName (root : Token) (s : Cursor) :=
  if !s.logicalFrame then root else if (token s).text == "(" then root.unquoted.callee else root.unquoted

/-- A call uses its authored name and explicit type arguments. A place
    keeps its slot identity and leaves any following infix operator unread. -/
inductive Applied (root : Token) (s : Cursor) : Token → Cursor → Prop
  | same (absent : ¬∃ stop, Candidate s stop) : Applied root s (plainName root s) s
  | typed (args : Candidate s stop) (whole : WholeNumbers s.tokens s.pos stop) : Applied root s (nameAt root s stop) {s with pos := stop}

def find (s : Cursor) :=
  if s.logicalFrame && (token s).text == "<" then
    (angleEnd s.tokens (s.pos+1) 1).filter fun stop =>
      let ws := words s.tokens s.pos stop
      !(!s.tokens[stop+1]?.any (·.text == ")") && ws.contains "," && s.indexesValue stop)
  else none

theorem find_iff : find s = some stop ↔ Candidate s stop := by
  unfold find Candidate
  split <;> simp_all [←angleEnd_iff,Option.filter_eq_some]

private theorem comma (xs : List Token) :
    xs.any (·.text == ",") = (xs.map (·.text)).contains "," := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem application_step :
    applicationName root s =
      match find s with
      | none => .ok (plainName root s) s
      | some stop =>
        match splitNumber? s.tokens s.pos stop with
        | none => .ok (nameAt root s stop) {s with pos := stop}
        | some t => syntaxError t "write one integer or separate terms with an operator" s := by
  simp only [applicationName,bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,peek_eq,find,plainName]
  cases flag : s.logicalFrame <;> by_cases first : (token s).text = "<"
  all_goals try { simp [first]; rfl }
  all_goals try {by_cases call : (token s).text = "(" <;> simp [call] <;> rfl}
  simp only [first,bne_self_eq_false,beq_self_eq_true,Bool.not_true,Bool.and_true,Bool.or_false,Bool.false_eq_true,if_true,if_false]
  cases r : angleEnd s.tokens (s.pos+1) 1
  · rfl
  · rename_i pos
    simp only [nameAt,words,Array.toList_extract,List.extract,Option.filter,comma]
    let ws := words s.tokens s.pos pos
    cases hit : !s.tokens[pos+1]?.any (·.text == ")") && ws.contains "," && s.indexesValue pos <;>
      unfold ws words at hit <;> simp only [hit]
    · cases gap : splitNumber? s.tokens s.pos pos <;> simp [checkNumerals,gap] <;> rfl
    · rfl

theorem application_iff : Reads (applicationName root) s name t ↔ Applied root s name t := by
  unfold Reads
  rw [application_step]
  constructor
  · cases hit : find s with
    | none =>
      intro eq
      cases eq
      exact .same (by rintro ⟨stop,h⟩; rw [find_iff.mpr h] at hit; contradiction)
    | some stop =>
      dsimp only
      cases gap : splitNumber? s.tokens s.pos stop
      · intro eq
        cases eq
        exact .typed (find_iff.mp hit) ((splitNumber_iff ..).mp gap)
      · intro eq
        contradiction
  · intro form
    cases form with
    | same no =>
      cases hit : find s with
      | none => rfl
      | some stop => exact (no ⟨stop,find_iff.mp hit⟩).elim
    | typed h whole => simp only [find_iff.mpr h,(splitNumber_iff ..).mpr whole]

theorem Applied.span (h : Applied root s n t) : Span s t := by
  cases h with
  | same _ => exact .refl
  | @typed stop args _ =>
    have pos := args.2.2.1.extent.1
    exact ⟨rfl,show s.pos ≤ stop by omega⟩

end ViveProofs.Parser.Applications
