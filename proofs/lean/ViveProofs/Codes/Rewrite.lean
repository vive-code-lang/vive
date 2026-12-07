-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Membership

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

open Vive.Surface (Token failAt)

/-- Family substitutions produce one joined token. A source occurrence
    consumes the family, both colon tokens and the member. -/
def label (codes : Codes) (t : Token) (xs : List Token) : Option CodeLabel := do
  let ref ← CodeLabel.joined? t.text codes <|> match xs with
    | a::b::c::_ => if a.text = ":" ∧ b.text = ":" then some ⟨t.text,c.text,3,.ordinal⟩ else none
    | _ => none
  if xs[ref.extra]?.any (·.text == ".") && !xs[ref.extra+2]?.any (·.text == "(")
      && ref.read == .ordinal && Vive.Identifier.valid ref.member then
    if let some term := xs[ref.extra+1]?.bind (fun t => CodeRead.suffix? codes ref.family t.text) then
      return {ref with read := term, extra := ref.extra + 2}
  return ref

def reference (codes : Codes) (subset : Option String) (t : Token) (tail : List Token) :=
  match subset with
  | none => label codes t tail
  | some family =>
    if t.text == "," || t.text == "]" then none else some ⟨family,t.text,0,.ordinal⟩

def token (source : Token) (n : Nat) := {source with text := toString n}

def unknown (path : String) (t : Token) (family name : String) : Except String (List Token) :=
  failAt path t.toSite "S_SYNTAX" s!"unknown code '{family}::{name}'"

private theorem marker (xs : List Token) :
    (do
      guard (xs[0]?.any (·.text == ":") && xs[1]?.any (·.text == ":"))
      return CodeLabel.mk name (← xs[2]?).text 3 .ordinal) =
    (match xs with
    | a::b::c::_ => if a.text = ":" ∧ b.text = ":" then some ⟨name,c.text,3,.ordinal⟩ else none
    | _ => none : Option CodeLabel) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c,xs⟩⟩⟩ <;> simp [guard] <;> split <;> simp_all

private theorem label_at (ts : Array Token) (inside : i < ts.size) :
    Codes.codeAt? ts[i].text ts i codes = label codes ts[i] (ts.toList.drop (i+1)) := by
  have test := marker (name := ts[i].text) (ts.toList.drop (i+1))
  simp only [List.getElem?_drop, Array.getElem?_toList, Nat.add_zero] at test
  unfold Codes.codeAt? label
  rw [← test]
  simp only [List.getElem?_drop, Array.getElem?_toList, Nat.add_assoc]
  rfl

/-- One reference contributes a decimal literal or the membership test after
    an `in` token. Other token sequences pass through unchanged. -/
def fragment (codes : Codes) (path : String) (before : List Token) (t : Token)
    (family member : String) (read := CodeRead.ordinal) : Except String (List Token) :=
  match group? codes family with
  | none => failAt path t.toSite "S_SYNTAX" (if member == "[" then s!"unknown code family '{family}'"
      else s!"unknown code '{family}::{member}'")
  | some group =>
    if member = "[" ∧ before.getLast?.any (·.text == "in") then .ok [{t with text := "["}]
    else if member = "*" then
      if before.getLast?.any (·.text == "in") then .ok (group.membership t.toSite).toList
      else failAt path t.toSite "S_SYNTAX" "use a whole code family after 'in'"
    else
      match group.byName[member]? with
      | none => unknown path t family member
      | some i =>
        match read with
        | .mask =>
          if i < 64 then .ok [token t (1 <<< i)]
          else failAt path t.toSite "S_SYNTAX" s!"code '{family}::{member}' does not fit a word mask"
        | .ordinal => .ok [token t i]
        | .column table => .ok [t.toSite.token table,t.toSite.token "[",token t i,t.toSite.token "]"]

private theorem back (out : Array Token) : out.back? = out.toList.getLast? := by
  simp [Array.back?,List.getLast?_eq_getElem?]

theorem expansion {family : String} (out : Array Token) :
    (Codes.expand codes path out t family name mask).map Array.toList =
      (fragment codes path out.toList t family name mask).map (out.toList ++ ·) := by
  unfold Codes.expand fragment Vive.Surface.Frame.Codes.group? group?
  cases codes.direct[family]? <|> codes.indirect.bind (· family) with
  | none => rfl
  | some g =>
    dsimp only
    simp only [← back, Bool.and_eq_true, beq_iff_eq]
    by_cases start : name = "[" ∧ out.back?.any (·.text == "in")
    · simp [start,Except.map,pure,Except.pure]
    simp only [start,↓reduceIte]
    by_cases star : name = "*"
    · simp only [star,beq_self_eq_true,↓reduceIte,← back]
      cases out.back?.any (·.text == "in") <;> simp [failAt, Except.map,bind,Except.bind,pure,Except.pure]
    · simp only [beq_iff_eq,star,↓reduceIte]
      unfold CodeGroup.value
      cases g.byName[name]? with
      | none => rfl
      | some i =>
        by_cases fits : i < 64 <;> cases mask <;>
          simp [fits,CodeGroup.bit,failAt,token,Except.map,bind,Except.bind,pure,Except.pure]

/-- The scanner preserves the full output prefix and pinpoints the first error. -/
inductive RewriteFrom (codes : Codes) (path : String) :
    Option String → List Token → List Token → Except String (List Token) → Prop
  | done : RewriteFrom codes path subset pre [] (.ok pre)
  | plain (h : reference codes subset t tail = none)
      (next : RewriteFrom codes path (if t.text == "]" then none else subset) (pre ++ [t]) tail result) :
      RewriteFrom codes path subset pre (t::tail) result
  | named (h : reference codes subset t tail = some ⟨f,m,extra,mask⟩) (found : fragment codes path pre t f m mask = .ok xs)
      (next : RewriteFrom codes path (if m == "[" then some f else subset) (pre ++ xs) (tail.drop extra) result) :
      RewriteFrom codes path subset pre (t::tail) result
  | invalid (h : reference codes subset t tail = some ⟨f,m,extra,mask⟩) (bad : fragment codes path pre t f m mask = .error e) :
      RewriteFrom codes path subset pre (t::tail) (.error e)

abbrev Rewrite (codes : Codes) (path : String) := RewriteFrom codes path none

theorem RewriteFrom.unique (a : RewriteFrom codes path subset pre ts r) (b : RewriteFrom codes path subset pre ts s) : r = s := by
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

private theorem process (codes : Codes) (path : String) (ts : Array Token) (i : Nat) (subset : Option String) (acc : Array Token) :
    RewriteFrom codes path subset acc.toList (ts.toList.drop i) ((Codes.resolve.go codes path ts i subset acc).map Array.toList) := by
  rw [Codes.resolve.go]
  by_cases inside : i < ts.size
  · rw [dif_pos inside, List.drop_eq_getElem_cons (l := ts.toList) inside]
    let tail := ts.toList.drop (i+1)
    dsimp only
    rw [label_at ts inside]
    conv =>
      enter [6, 2, 2]
      change reference codes subset ts[i] tail
    cases h : reference codes subset ts[i] tail with
    | none =>
      apply RewriteFrom.plain h
      simpa using process codes path ts (i+1) (if ts[i].text == "]" then none else subset) (acc.push ts[i])
    | some triple =>
      obtain ⟨f,m,extra,mask⟩ := triple
      dsimp only
      have shape := expansion (codes := codes) (path := path) (t := ts[i]) (family := f) (name := m) (mask := mask) acc
      cases read : codes.expand path acc ts[i] f m mask <;> cases part : fragment codes path acc.toList ts[i] f m mask <;>
          simp [read,part,Except.map] at shape
      · cases shape
        exact RewriteFrom.invalid h part
      · rename_i next piece
        change RewriteFrom codes path _ _ _ ((Codes.resolve.go codes path ts (i+1+extra) (if m == "[" then some f else subset) next).map Array.toList)
        apply RewriteFrom.named h part
        simpa [shape,tail] using process codes path ts (i+1+extra) (if m == "[" then some f else subset) next
  · rw [dif_neg inside, List.drop_eq_nil_of_le (as := ts.toList) (Nat.le_of_not_gt inside)]
    exact .done
termination_by ts.size - i

theorem resolve_iff (codes : Codes) (ts : Array Token) :
    (codes.resolve path ts).map Array.toList = result ↔ Rewrite codes path [] ts.toList result := by
  have parsed : Rewrite codes path [] ts.toList ((codes.resolve path ts).map Array.toList) := process codes path ts 0 none #[]
  exact ⟨fun eq => eq ▸ parsed, RewriteFrom.unique parsed⟩

end ViveProofs.Codes
