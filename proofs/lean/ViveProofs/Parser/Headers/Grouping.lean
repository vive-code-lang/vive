-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Start

/-! Each direct signature token is retained, with a comma only at a
    spaced, top-level boundary between groups. -/
namespace ViveProofs.Parser.Headers.Direct
open Vive.Surface (Token)
open Vive.Surface.Frame.Logical.Direct (consume separator afterDefault? bodyMarker completes scan)
abbrev Context := Vive.Surface.Frame.Logical.Direct.Group

def Boundary (st : Context) (prior t next : Token) :=
  st.nesting = st.level ∧ prior.endColumn < t.column ∧ prior.text ∉ [":","=","&","@",".","|"] ∧
    ((st.closed ∧ (Grammar.Lexical.Name t.text (!st.inputs) ∨ t.text = "?" ∨ t.text = "..")) ∨
      (st.kind == .bare ∧ st.names ∧ (t.text ∈ ["edit","val","take","?","..","&"] ∨
        (Grammar.Lexical.Name t.text (!st.inputs) ∧ next.text ∈ ["(", "[", "."]))))

theorem separator_iff : separator st prior t next ↔ Boundary st prior t next := by
  simp [separator,Boundary,Vive.Surface.Frame.Logical.startsSelector,Vive.Surface.Frame.Logical.Direct.mode,Grammar.Lexical.name_iff,and_assoc,or_assoc]

def AfterLiteral (ts : Array Token) (i : Nat) (word : String) : Prop :=
  let j := i + if ts[i+1]?.any (·.text == "-") then 2 else 1
  if ts[j]?.any (·.text.front.isDigit) then ts[j+1]?.map (·.text) = some word
  else ts[i+2]?.any (·.text == ".") ∧
    ts[i+1]?.any (fun t => (Vive.Surface.Intrinsic.integer? t.text).isSome) ∧ ts[i+4]?.map (·.text) = some word

theorem afterDefault_iff {word : String} : afterDefault? ts i = some word ↔ AfterLiteral ts i word := by
  simp only [afterDefault?,AfterLiteral]
  split <;> split <;> simp_all [and_assoc]

def InputLiteral (ts : Array Token) (i : Nat) :=
  ∃ w, AfterLiteral ts i w ∧ (w ∈ ["->","!",",","?","..","=","=>","<eof>"] ∨ Grammar.Lexical.Name w false)

theorem inputLiteral_iff : Vive.Surface.Frame.Logical.Direct.inputInitializer ts i ↔ InputLiteral ts i := by
  unfold Vive.Surface.Frame.Logical.Direct.inputInitializer InputLiteral
  simp only [←afterDefault_iff]
  cases afterDefault? ts i <;> simp [Vive.Surface.Frame.Logical.Direct.endInputs,Grammar.Lexical.name_iff,or_assoc]

open Vive.Surface.Frame.Logical (bodyMarker? bareInputs)
open Vive.Surface.Frame.Logical.Direct (firstMarker? nesting endInputs)

def ResultLiteral (ts : Array Token) (i : Nat) :=
  ∃ w, AfterLiteral ts i w ∧ w ∈ ["!","=","=>"]

/-- A binding stops at the first outer marker after its inputs.
    An inline procedure can also default a trailing result group. -/
def BodyMark (ts : Array Token) (results inputs : Bool) (i d : Nat) (word : String) :=
  let marker := if inputs then ¬InputLiteral ts i else results → ¬ResultLiteral ts i
  d = 0 ∧ (word = "=>" ∨ word = "=" ∧ marker)

theorem marker_iff : (d == 0 && bodyMarker ts i w r b) ↔ BodyMark ts r b i d w := by
  cases b <;> simp [bodyMarker,BodyMark,←inputLiteral_iff]
  cases r <;> simp [Vive.Surface.Frame.Logical.bodyMarkers,ResultLiteral,←afterDefault_iff]
  cases afterDefault? ts i <;> simp

inductive FirstMarker (ts : Array Token) (r : Bool) : Bool → Nat → Nat → Nat → Prop
  | here (h : i < ts.size) (hit : BodyMark ts r b i d ts[i].text) : FirstMarker ts r b i d i
  | next (h : i < ts.size) (skip : ¬BodyMark ts r b i d ts[i].text)
      (tail : FirstMarker ts r (b && !(d == 0 && endInputs ts[i].text)) (i+1) (nesting d ts[i].text) j) :
      FirstMarker ts r b i d j

private theorem found (h : firstMarker? ts r b i d = some j) : FirstMarker ts r b i d j := by
  rw [firstMarker?] at h
  split at h
  · rename_i f
    dsimp only at h
    split at h
    · rename_i hit
      cases Option.some.inj h
      exact .here f (marker_iff.mp hit)
    · rename_i skip
      exact .next f (mt marker_iff.mpr skip) (found h)
  · cases h
termination_by ts.size - i

private theorem located (h : FirstMarker ts r b i d j) : firstMarker? ts r b i d = some j := by
  induction h with
  | here f hit => rw [firstMarker?]; simp only [f,↓reduceDIte,marker_iff,hit,↓reduceIte]
  | next f skip _ ih => rw [firstMarker?]; simp only [f,↓reduceDIte,marker_iff,skip,↓reduceIte,ih]

theorem bodyMarker_iff : bodyMarker? ts r = some i ↔ FirstMarker ts r (bareInputs ts) 0 0 i :=
  ⟨found,located⟩

def End (st : Context) (ts : Array Token) (i : Nat) (t : Token) :=
  BodyMark ts (!st.inputs) (st.inputs && (st.names || st.closed)) i st.nesting t.text ∨
    (st.nesting = 0 ∧ st.inputs ∧ t.text ∈ ["->","!"]) ∨
    (st.nesting = 0 ∧ t.text = "ok" ∧ word ts (i-1) = some ")")

theorem completes_iff : completes st ts i t.text ↔ End st ts i t := by
  simp [completes,End,←marker_iff,endInputs,and_or_left,word_test,or_assoc]

inductive Grouping (ts : Array Token) : Nat → Context → List Token → Nat → Prop
  | end_ (last : ts.size ≤ i+1) : Grouping ts i st [] i
  | clause (here : i+1 < ts.size) (end_ : End st ts i ts[i]) : Grouping ts i st [] i
  | next (here : i+1 < ts.size) (more : ¬End st ts i ts[i]) (same : ¬Boundary st ts[i-1] ts[i] ts[i+1])
      (tail : Grouping ts (i+1) (consume st ts[i-1] ts[i]) xs j) :
      Grouping ts i st (ts[i] :: xs) j
  | comma (here : i+1 < ts.size) (more : ¬End st ts i ts[i]) (split_ : Boundary st ts[i-1] ts[i] ts[i+1])
      (tail : Grouping ts (i+1) (consume st.restart ts[i-1] ts[i]) xs j) :
      Grouping ts i st ((ts[i].toSite.token ",") :: ts[i] :: xs) j

theorem grouping (ts : Array Token) (i : Nat) (st : Context) : ∃ xs j, Grouping ts i st xs j := by
  by_cases last : ts.size ≤ i+1
  · exact ⟨[],i,.end_ last⟩
  have here : i+1 < ts.size := by omega
  by_cases stop : End st ts i ts[i]
  · exact ⟨[],i,.clause here stop⟩
  by_cases boundary : Boundary st ts[i-1] ts[i] ts[i+1]
  · obtain ⟨_,_,tail⟩ := grouping ts (i+1) (consume st.restart ts[i-1] ts[i])
    exact ⟨_,_,.comma here stop boundary tail⟩
  · obtain ⟨_,_,tail⟩ := grouping ts (i+1) (consume st ts[i-1] ts[i])
    exact ⟨_,_,.next here stop boundary tail⟩
termination_by ts.size - i

theorem Grouping.result (h : Grouping ts i st xs j) (acc : Array Token) :
    scan ts i st acc = (acc ++ xs.toArray,j) := by
  induction h generalizing acc with
  | end_ last => rw [scan,dif_neg (by omega)]; simp
  | clause here stop => rw [scan,dif_pos here]; simp [completes_iff,stop]
  | next here more no tail ih | comma here more no tail ih =>
    rw [scan,dif_pos here]
    simp only [completes_iff,more,separator_iff,no,↓reduceIte,ih,Prod.mk.injEq,and_true]
    apply Array.toList_inj.mp
    simp

theorem Grouping.forward (h : Grouping ts i st xs j) : i ≤ j := by induction h <;> omega
theorem Grouping.bound (h : Grouping ts i st xs j) (inside : i < ts.size) : j < ts.size := by induction h <;> omega

theorem Grouping.unique (a : Grouping ts i st xs j) (b : Grouping ts i st ys k) : xs = ys ∧ j = k := by
  simpa using (a.result #[]).symm.trans (b.result #[])

end ViveProofs.Parser.Headers.Direct
