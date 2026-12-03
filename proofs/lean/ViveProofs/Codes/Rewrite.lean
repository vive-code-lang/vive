-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Membership

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

open Vive.Surface (Token failAt)

/-- Family substitutions produce one joined token. A source occurrence
    consumes the family, both colon tokens and the member. -/
def label (t : Token) (xs : List Token) : Option (String × String × Nat) :=
  match Codes.qualified? t.text with
  | some (f,m) => some (f,m,0)
  | none =>
    match xs with
    | a::b::c::_ => if a.text = ":" ∧ b.text = ":" then some (t.text,c.text,3) else none
    | _ => none

def token (source : Token) (n : Nat) := {source with text := toString n}

def unknown (path : String) (t : Token) (family name : String) : Except String (List Token) :=
  failAt path t.toSite "S_SYNTAX" s!"unknown code '{family}::{name}'"

private theorem marker (xs : List Token) :
    (do
      guard (xs[0]?.any (·.text == ":") && xs[1]?.any (·.text == ":"))
      return (name,(← xs[2]?).text,3)) =
    (match xs with
    | a::b::c::_ => if a.text = ":" ∧ b.text = ":" then some (name,c.text,3) else none
    | _ => none : Option (String × String × Nat)) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c,xs⟩⟩⟩ <;> simp [guard] <;> split <;> simp_all

private theorem label_at (ts : Array Token) (inside : i < ts.size) :
    Codes.codeAt? ts[i].text ts i = label ts[i] (ts.toList.drop (i+1)) := by
  have test := marker (name := ts[i].text) (ts.toList.drop (i+1))
  simp only [List.getElem?_drop, Array.getElem?_toList, Nat.add_zero] at test
  simp only [Codes.codeAt?,label]
  cases Codes.qualified? ts[i].text with
  | none => exact test
  | some pair => cases pair; rfl

/-- One reference contributes a decimal literal or the membership test after
    an `in` token. Other token sequences pass through unchanged. -/
def fragment (codes : Codes) (path : String) (before : List Token) (t : Token)
    (family member : String) : Except String (List Token) :=
  match group? codes family with
  | none => unknown path t family member
  | some group =>
    if member = "*" then
      if before.getLast?.any (·.text == "in") then .ok (group.membership t.toSite).toList
      else failAt path t.toSite "S_SYNTAX" "use a whole code family after 'in'"
    else
      match group.byName[member]? with
      | none => unknown path t family member
      | some i => .ok [token t i]

private theorem back (out : Array Token) : out.back? = out.toList.getLast? := by
  simp [Array.back?,List.getLast?_eq_getElem?]

theorem expansion {family : String} (out : Array Token) :
    (Codes.expand codes path out t family name).map Array.toList =
      (fragment codes path out.toList t family name).map (out.toList ++ ·) := by
  unfold Codes.expand fragment Vive.Surface.Frame.Codes.group? group?
  cases codes.direct[family]? <|> codes.indirect.bind (· family) with
  | none => rfl
  | some g =>
    dsimp only
    by_cases star : name = "*"
    · simp only [star,beq_self_eq_true,↓reduceIte,← back]
      cases out.back?.any (·.text == "in") <;> simp [failAt, Except.map,bind,Except.bind,pure,Except.pure]
    · simp only [beq_iff_eq,star,↓reduceIte]
      cases g.byName[name]? <;> simp [unknown,failAt,token,Except.map,bind,Except.bind,pure,Except.pure]

/-- The scanner preserves the full output prefix and pinpoints the first error. -/
inductive Rewrite (codes : Codes) (path : String) :
    List Token → List Token → Except String (List Token) → Prop
  | done : Rewrite codes path pre [] (.ok pre)
  | plain (h : label t tail = none) (next : Rewrite codes path (pre ++ [t]) tail result) :
      Rewrite codes path pre (t::tail) result
  | named (h : label t tail = some (f,m,extra)) (found : fragment codes path pre t f m = .ok xs)
      (next : Rewrite codes path (pre ++ xs) (tail.drop extra) result) :
      Rewrite codes path pre (t::tail) result
  | invalid (h : label t tail = some (f,m,extra)) (bad : fragment codes path pre t f m = .error e) :
      Rewrite codes path pre (t::tail) (.error e)

theorem Rewrite.unique (a : Rewrite codes path pre ts r) (b : Rewrite codes path pre ts s) : r = s := by
  induction a generalizing s with
  | done => cases b; rfl
  | plain h _ ih =>
    cases b with
    | plain _ tail => exact ih tail
    | named present => rw [h] at present; contradiction
    | invalid present => rw [h] at present; contradiction
  | named h hit _ ih =>
    cases b with
    | plain absent => rw [h] at absent; contradiction
    | named present other tail =>
      cases Option.some.inj (h.symm.trans present)
      cases Except.ok.inj (hit.symm.trans other)
      exact ih tail
    | invalid present bad =>
      cases Option.some.inj (h.symm.trans present)
      rw [hit] at bad
      contradiction
  | invalid h bad =>
    cases b with
    | plain absent => rw [h] at absent; contradiction
    | named present other _ =>
      cases Option.some.inj (h.symm.trans present)
      rw [bad] at other
      contradiction
    | invalid present other =>
      cases Option.some.inj (h.symm.trans present)
      cases Except.error.inj (bad.symm.trans other)
      rfl

private theorem process (codes : Codes) (path : String) (ts : Array Token) (i : Nat) (acc : Array Token) :
    Rewrite codes path acc.toList (ts.toList.drop i) ((Codes.resolve.go codes path ts i acc).map Array.toList) := by
  rw [Codes.resolve.go]
  by_cases inside : i < ts.size
  · rw [dif_pos inside, List.drop_eq_getElem_cons (l := ts.toList) inside]
    let tail := ts.toList.drop (i+1)
    dsimp only
    rw [label_at ts inside]
    cases named : label ts[i] tail with
    | none =>
      apply Rewrite.plain named
      simpa using process codes path ts (i+1) (acc.push ts[i])
    | some triple =>
      obtain ⟨f,m,extra⟩ := triple
      dsimp only
      have shape := expansion (codes := codes) (path := path) (t := ts[i]) (family := f) (name := m) acc
      cases read : codes.expand path acc ts[i] f m <;> cases part : fragment codes path acc.toList ts[i] f m <;>
          simp [read,part,Except.map] at shape
      · cases shape
        exact Rewrite.invalid named part
      · rename_i next piece
        change Rewrite codes path _ _ ((Codes.resolve.go codes path ts (i+1+extra) next).map Array.toList)
        apply Rewrite.named named part
        simpa [shape,tail] using process codes path ts (i+1+extra) next
  · rw [dif_neg inside, List.drop_eq_nil_of_le (as := ts.toList) (Nat.le_of_not_gt inside)]
    exact .done
termination_by ts.size - i

theorem resolve_iff (codes : Codes) (ts : Array Token) :
    (codes.resolve path ts).map Array.toList = result ↔ Rewrite codes path [] ts.toList result := by
  have parsed : Rewrite codes path [] ts.toList ((codes.resolve path ts).map Array.toList) := process codes path ts 0 #[]
  exact ⟨fun eq => eq ▸ parsed, parsed.unique⟩

end ViveProofs.Codes
