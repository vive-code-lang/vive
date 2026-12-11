-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Cursor

/-! Tentative type arguments on a logical callee. Each closing angle
    requires an outstanding opener. The first balanced prefix must
    lead directly to an argument list before the cursor can advance. -/
namespace ViveProofs.Parser.Applications
open Vive.Surface
open Vive.Surface.Parser (applicationName angleDepth angleEnd)

def piece (w : String) : Prop := Vive.Identifier.valid w ∨ w.front.isDigit ∨ w ∈ [",",".","-"]

def Depth (prior w : String) (before after : Nat) : Prop :=
  match w with
  | "<" => after = before + 1
  | ">" => before = after + 1
  | "&" => prior ∈ ["<",","] ∧ before = after
  | ">>" => before = after + 2
  | _ => piece w ∧ before = after

theorem depth_iff : angleDepth prior w before = some after ↔ Depth prior w before after := by
  unfold angleDepth Depth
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
inductive Look (ts : Array Token) : Nat → Nat → Nat → Prop
  | close (i : p < ts.size) (step : Depth ts[p-1].text ts[p].text d 0)
      (call : ts[p+1]?.map (·.text) = some "(") : Look ts p d (p+1)
  | next (i : p < ts.size) (step : Depth ts[p-1].text ts[p].text d (n+1))
      (rest : Look ts (p+1) (n+1) end_) : Look ts p d end_

private theorem call_iff (x : Option Token) :
    x.any (·.text == "(") = true ↔ x.map (·.text) = some "(" := by cases x <;> simp

private theorem sound (h : angleEnd ts p d = some stop) : Look ts p d stop := by
  rw [angleEnd] at h
  split at h
  · rename_i i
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

private theorem complete (h : Look ts p d stop) : angleEnd ts p d = some stop := by
  induction h with
  | close at_ step call => rw [angleEnd,dif_pos at_,depth_iff.mpr step]; simp [(call_iff _).mpr call]
  | next at_ step _ ih => rw [angleEnd,dif_pos at_,depth_iff.mpr step]; exact ih

theorem angleEnd_iff : angleEnd ts p d = some stop ↔ Look ts p d stop := ⟨sound,complete⟩

theorem Look.extent (h : Look ts p d stop) : p < stop ∧ stop < ts.size ∧ ts[stop]?.map (·.text) = some "(" := by
  induction h with
  | @close p d _ _ call =>
    refine ⟨by omega, ?_, call⟩
    by_cases last : p+1 < ts.size
    · exact last
    · simp [Array.getElem?_eq_none (Nat.le_of_not_gt last)] at call
  | next _ _ _ ih => exact ⟨by omega,ih.2⟩

def words (ts : Array Token) (start stop : Nat) : List String :=
  ((ts.toList.drop start).take (stop-start)).map (·.text)

def Candidate (s : Cursor) (stop : Nat) :=
  s.logicalFrame = true ∧ (token s).text = "<" ∧ Look s.tokens (s.pos+1) 1 stop

private theorem words_cons (here : p < ts.size) (end_ : p < stop) :
    words ts p stop = ts[p].text :: words ts (p+1) stop := by
  unfold words
  rw [List.drop_eq_getElem_cons (show p < ts.toList.length by simpa), show stop-p = (stop-(p+1))+1 by omega]
  simp

private def starts (w : String) := if w = "<" then 1 else 0
private def ends (w : String) := if w = ">" then 1 else if w = ">>" then 2 else 0

def opens (ws : List String) := (ws.map starts).sum
def closes (ws : List String) := (ws.map ends).sum

private theorem Depth.counts (step : Depth prior w n k) : n + starts w = k + ends w := by
  unfold Depth at step
  split at step <;> simp_all [starts,ends]

@[simp] private theorem opens_cons : opens (w :: ws) = starts w + opens ws := rfl
@[simp] private theorem closes_cons : closes (w :: ws) = ends w + closes ws := rfl

private theorem Look.balance (h : Look ts p depth stop) :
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

private theorem Look.before (h : Look ts p depth stop) (positive : depth > 0) (left : p ≤ i) (right : i < stop) :
    closes (words ts p i) < depth + opens (words ts p i) := by
  induction h with
  | @close p d here step _ =>
    have eq : p = i := by omega
    subst i
    simpa [words,opens,closes]
  | @next p d n stop here step rest ih =>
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
  obtain ⟨_,start,tail⟩ := h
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
  obtain ⟨a,b,c⟩ := h.2.2.extent
  exact ⟨by omega,b,c⟩

def nameAt (root : Token) (s : Cursor) (stop : Nat) :=
  let args := ((s.tokens.toList.drop s.pos).take (stop-s.pos)).map (·.callee.text)
  {root.callee with text := root.callee.text ++ String.join args}

def plainName (root : Token) (s : Cursor) :=
  if s.logicalFrame && (token s).text == "(" then root.callee else root

/-- A call uses its authored name and explicit type arguments. A place
    keeps its slot identity and leaves any following infix operator unread. -/
inductive Applied (root : Token) (s : Cursor) : Token → Cursor → Prop
  | same (absent : ¬∃ stop, Candidate s stop) : Applied root s (plainName root s) s
  | typed (args : Candidate s stop) : Applied root s (nameAt root s stop) {s with pos := stop}

def find (s : Cursor) :=
  if s.logicalFrame && (token s).text == "<" then angleEnd s.tokens (s.pos+1) 1 else none

theorem find_iff : find s = some stop ↔ Candidate s stop := by
  unfold find Candidate
  split <;> simp_all [angleEnd_iff]

private theorem implementation :
    applicationName root s =
      match find s with
      | none => .ok (plainName root s) s
      | some stop => .ok (nameAt root s stop) {s with pos := stop} := by
  simp only [applicationName,bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,peek_eq,find,plainName]
  cases flag : s.logicalFrame <;> by_cases first : (token s).text = "<"
  all_goals simp [first]
  all_goals try rfl
  all_goals try {by_cases call : (token s).text = "(" <;> simp [call] <;> rfl}
  cases r : angleEnd s.tokens (s.pos+1) 1
  · rfl
  · simp [nameAt,Array.toList_extract,List.extract]
    rfl

theorem application_iff : Reads (applicationName root) s name t ↔ Applied root s name t := by
  unfold Reads
  rw [implementation]
  constructor
  · cases hit : find s with
    | none =>
      intro eq
      cases eq
      exact .same (by rintro ⟨stop,h⟩; rw [find_iff.mpr h] at hit; contradiction)
    | some stop =>
      intro eq
      cases eq
      exact .typed (find_iff.mp hit)
  · intro form
    cases form with
    | same no =>
      cases hit : find s with
      | none => rfl
      | some stop => exact (no ⟨stop,find_iff.mp hit⟩).elim
    | typed h => rw [find_iff.mpr h]

theorem Applied.span (h : Applied root s n t) : Span s t := by
  cases h with
  | same _ => exact .refl
  | @typed stop args =>
    have pos := args.2.2.extent.1
    exact ⟨rfl,show s.pos ≤ stop by omega⟩

end ViveProofs.Parser.Applications
