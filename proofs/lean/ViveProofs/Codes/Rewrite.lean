-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Membership

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Source (labelName)
open Vive.Core.Result (bind_ok)

open Vive.Surface (Site Token failAt SyntaxResult)

/-- A family path precedes the selector and member. -/
@[simp] def writtenLabel (name : String) (extra : Nat) : List Token → Option CodeLabel
  | a :: key :: rest =>
    if a.text = "::" then some ⟨labelName name,labelName key.text,extra,.ordinal⟩
    else if a.text = "." then
      (writtenLabel key.text (extra+2) rest).map fun ref => {ref with family := labelName name ++ "." ++ ref.family}
    else none
  | _ => none

def label (codes : Codes) (t : Token) (xs : List Token) : Option CodeLabel := do
  let name := t.operandName.text
  let ref ← CodeLabel.joined? name codes <|> writtenLabel name 2 xs
  if ref.read != .ordinal then return ref
  let next := xs[ref.extra]?
  if next.any (·.text == ".") then
    let field := xs[ref.extra+1]?
    if ref.member == "*" && field.any (fun t => labelName t.text == "len") then
      return {ref with read := .count, extra := ref.extra + 2}
    if !xs[ref.extra+2]?.any (·.text == "(") && Vive.Identifier.valid ref.member true then
      if let some term := field.bind (fun t => CodeRead.suffix? codes ref.family t.text) then
        return {ref with read := term, extra := ref.extra + 2}
  else if next.any (·.text == "[") && Vive.Identifier.valid ref.member true then
    return {ref with member := "*", read := .column ⟨ref.family,ref.member⟩}
  return ref

/-- Every item of a subset uses the family's site, even for a
    forwarded item with a different lexical origin. -/
def atRef (codes : Codes) (subset : Option (String × Site)) (t : Token) :=
  codes.atSite (subset.elim t.toSite Prod.snd)

def reference (codes : Codes) (subset : Option (String × Site)) (t : Token) (tail : List Token) :=
  match subset with
  | none => label (atRef codes subset t) t tail
  | some (family,_) =>
    if t.text == "," || t.text == "]" then none else some ⟨family,labelName t.operandName.text,0,.ordinal⟩

def token (source : Token) (n : Nat) := {source with text := toString n}

def unknown (path : String) (t : Token) (family name : String) : Except String (List Token) :=
  failAt path t.toSite "S_SYNTAX" s!"unknown code '{family}::{name}'"

private theorem decorated (ts : Array Token) (i extra : Nat) (name pre : String) :
    CodeLabel.written?.scan ts (pre ++ labelName name) i extra =
      (writtenLabel name extra (ts.toList.drop i)).map fun ref => {ref with family := pre ++ ref.family} := by
  rw [CodeLabel.written?.scan]
  split
  · rename_i h
    have one (j : Nat) (live : j < ts.size) :
        ts.toList.drop j = ts[j] :: ts.toList.drop (j+1) :=
      List.drop_eq_getElem_cons live
    rw [one i (by omega),one (i+1) h,writtenLabel]
    simp only [Bool.and_eq_true,beq_iff_eq]
    split <;> try rfl
    split <;> try rfl
    rw [decorated ts (i+2) (extra+2) _ (pre ++ labelName name ++ ".")]
    cases writtenLabel ts[i+1].text (extra+2) (ts.toList.drop (i+2)) <;> simp [String.append_assoc]
  · rename_i h
    have short : (ts.toList.drop i).length < 2 := by simp; omega
    generalize ts.toList.drop i = xs at *
    rcases xs with _ | ⟨a, _ | ⟨b,xs⟩⟩ <;> simp_all; omega
termination_by ts.size - i

private theorem marker (ts : Array Token) (i extra : Nat) (name : String) :
    CodeLabel.written? name ts i extra = writtenLabel name extra (ts.toList.drop i) := by
  simpa [CodeLabel.written?] using decorated ts i extra name ""

private theorem label_at (ts : Array Token) (inside : i < ts.size) :
    Codes.codeAt? ts[i].operandName.text ts i codes = label codes ts[i] (ts.toList.drop (i+1)) := by
  unfold Codes.codeAt? label
  rw [marker]
  simp only [List.getElem?_drop, Array.getElem?_toList, Nat.add_assoc]
  rfl

/-- One reference contributes a decimal literal or the membership test after
    an `in` token. Other token sequences pass through unchanged. -/
def fragment (codes : Codes) (path : String) (before : List Token) (t : Token)
    (family member : String) (read := CodeRead.ordinal) (reader : Option ColumnReader := none) : Except String (List Token) :=
  match group? codes family with
  | none =>
    let absent := failAt path t.toSite "S_SYNTAX" (codes.missingReference t family member read)
    match read with
    | .column table => if member = "*" then .ok [table.token t.toSite] else absent
    | _ => absent
  | some group =>
    if member = "[" ∧ before.getLast?.any (·.text == "in") then .ok [{t with text := "["}]
    else if member = "*" then
      match read with
      | .count => .ok [token t group.members.size]
      | .column table => .ok [table.token t.toSite]
      | _ =>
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
        | .ordinal | .count => .ok [token t i]
        | .column table =>
          match reader with
          | none => .ok [table.token t.toSite,t.toSite.token "[",token t i,t.toSite.token "]"]
          | some get =>
            match get group table.qualified i with
            | .error e => failAt path t.toSite "S_SYNTAX" e
            | .ok n => .ok [{t with text := n}]

private theorem back (out : Array Token) : out.back? = out.toList.getLast? := by
  simp [Array.back?,List.getLast?_eq_getElem?]

theorem expansion {family : String} (out : Array Token) :
    (SyntaxResult.inFile path (Codes.expand codes out t family name mask reader)).map Array.toList =
      (fragment codes path out.toList t family name mask reader).map (out.toList ++ ·) := by
  unfold Codes.expand fragment
  rw [show Vive.Surface.Frame.Codes.group? codes family = group? codes family from rfl]
  cases group? codes family with
  | none =>
    by_cases star : name = "*" <;> cases mask <;>
      simp [star,SyntaxResult.inFile,failAt,Except.map,bind,Except.bind,pure,Except.pure]
  | some g =>
    dsimp only
    simp only [← back, Bool.and_eq_true, beq_iff_eq]
    by_cases start : name = "[" ∧ out.back?.any (·.text == "in")
    · simp [start,Except.map,SyntaxResult.inFile,bind,Except.bind,pure,Except.pure]
    simp only [start,↓reduceIte]
    by_cases star : name = "*"
    · simp only [star,beq_self_eq_true,↓reduceIte,← back]
      cases mask <;> cases out.back?.any (·.text == "in") <;> simp [token,SyntaxResult.inFile, failAt, Except.map,bind,Except.bind,pure,Except.pure]
    · simp only [beq_iff_eq,star,↓reduceIte]
      unfold CodeGroup.value
      cases g.byName[name]? with
      | none => rfl
      | some i =>
        by_cases fits : i < 64 <;> cases mask <;>
          simp [fits,CodeGroup.bit,SyntaxResult.inFile,failAt,token,Except.map,bind,Except.bind,pure,Except.pure]
        all_goals cases reader <;> simp
        all_goals rename_i tab read; cases read g tab.qualified i <;> simp

/-- The scanner preserves the full output prefix and pinpoints the first error. -/
inductive RewriteCells (reader : Option ColumnReader) (codes : Codes) (path : String) :
    Option (String × Site) → List Token → List Token → Except String (List Token) → Prop
  | done : RewriteCells reader codes path subset pre [] (.ok pre)
  | plain (h : reference codes subset t tail = none)
      (next : RewriteCells reader codes path (if t.text == "]" then none else subset) (pre ++ [t]) tail result) :
      RewriteCells reader codes path subset pre (t::tail) result
  | named (h : reference codes subset t tail = some ⟨f,m,extra,mask⟩) (found : fragment (atRef codes subset t) path pre t f m mask reader = .ok xs)
      (next : RewriteCells reader codes path (if m == "[" then some (f,t.toSite) else subset) (pre ++ xs) (tail.drop extra) result) :
      RewriteCells reader codes path subset pre (t::tail) result
  | invalid (h : reference codes subset t tail = some ⟨f,m,extra,mask⟩) (bad : fragment (atRef codes subset t) path pre t f m mask reader = .error e) :
      RewriteCells reader codes path subset pre (t::tail) (.error e)

abbrev RewriteFrom := RewriteCells none
abbrev Rewrite (codes : Codes) (path : String) := RewriteFrom codes path none

theorem RewriteCells.unique (a : RewriteCells reader codes path subset pre ts r) (b : RewriteCells reader codes path subset pre ts s) : r = s := by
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

private def Skipped (ts : Array Token) (i : Nat) :=
  i = 0 ∨ ∀ name extra, writtenLabel name extra (ts.toList.drop i) = none

private theorem absent {xs : List Token} (miss : writtenLabel name n xs = none)
    (other : String) (extra : Nat) : writtenLabel other extra xs = none := by
  match xs with
  | [] | [_] => simp
  | a :: key :: tail =>
    by_cases select : a.text = "::"
    · simp [select] at miss
    by_cases dot : a.text = "."
    · simp [dot] at miss ⊢
      exact absent miss _ _
    · simp [select,dot]
termination_by xs.length

private theorem notSelected (h : label codes t xs = none) :
    writtenLabel t.operandName.text 2 xs = none := by
  cases read : writtenLabel t.operandName.text 2 xs with
  | none => rfl
  | some ref =>
    unfold label at h
    cases join : CodeLabel.joined? t.operandName.text codes <;> simp [read,join] at h <;>
      repeat' first | contradiction | split at h

private theorem passed (valid : Skipped ts skip)
    (h : reference codes subset t (ts.toList.drop (i+1)) = none) :
    Skipped ts (if subset.isNone && (ts[i+1]?.elim "" Token.text == ".") then i+3 else skip) := by
  split
  · rename_i dotted
    right
    by_cases enough : i+2 < ts.size
    · have live : i+1 < ts.size := by omega
      simp [live] at dotted
      obtain ⟨rfl,dot⟩ := dotted
      have miss := notSelected h
      rw [List.drop_eq_getElem_cons (l := ts.toList) live,
          List.drop_eq_getElem_cons (l := ts.toList) enough] at miss
      simp [dot] at miss
      exact absent miss
    · rw [List.drop_eq_nil_of_le (as := ts.toList) (by simp; omega)]
      simp
  · exact valid

private theorem process (codes : Codes) (path : String) (ts : Array Token) (i : Nat) (subset : Option (String × Site)) (acc : Array Token) (skip : Nat) (valid : Skipped ts skip) :
    RewriteCells reader codes path subset acc.toList (ts.toList.drop i) ((SyntaxResult.inFile path (Codes.bindReferences.go codes ts reader i subset acc skip)).map Array.toList) := by
  rw [Codes.bindReferences.go]
  by_cases inside : i < ts.size
  · rw [dif_pos inside, List.drop_eq_getElem_cons (l := ts.toList) inside]
    let tail := ts.toList.drop (i+1)
    dsimp only
    split
    · rename_i plain
      simp at plain
      obtain ⟨⟨rfl,unjoined⟩,next⟩ := plain
      have raw : CodeLabel.written? ts[i].operandName.text ts (i+1) 2 = none := by
        rcases next with hit | next
        · rw [marker, ← hit]
          exact (valid.resolve_left (by omega)) _ _
        rw [CodeLabel.written?, CodeLabel.written?.scan]
        split
        · have live : i+1 < ts.size := by omega
          simp [live] at next
          simp [next.1, next.2]
        · rfl
      have notCode : reference codes none ts[i] tail = none := by
        simp [tail,reference,label,CodeLabel.joined?,Codes.parts?,Text.scan_contains,guard,failure,unjoined,←marker,raw]
      apply RewriteCells.plain notCode
      simpa using process codes path ts (i+1) none (acc.push ts[i]) _ (passed valid notCode)
    rw [label_at ts inside]
    conv =>
      enter [7, 2, 2, 2]
      change reference codes subset ts[i] tail
    cases h : reference codes subset ts[i] tail with
    | none =>
      apply RewriteCells.plain h
      simpa using process codes path ts (i+1) (if ts[i].text == "]" then none else subset) (acc.push ts[i]) _ (passed valid h)
    | some triple =>
      obtain ⟨f,m,extra,mode⟩ := triple
      dsimp only
      let context := atRef codes subset ts[i]
      rw [show codes.atSite (subset.elim ts[i].toSite Prod.snd) = context from rfl]
      have shape := expansion (reader:=reader) (codes := context) (path := path) (t := ts[i]) (family := f) (name := m) (mask := mode) acc
      cases read : context.expand acc ts[i] f m mode reader <;> cases part : fragment context path acc.toList ts[i] f m mode reader <;>
          simp [read,part,SyntaxResult.inFile,failAt,Except.map] at shape
      · cases shape
        exact RewriteCells.invalid h part
      · rename_i next piece
        change RewriteCells reader codes path _ _ _ ((SyntaxResult.inFile path (Codes.bindReferences.go codes ts reader (i+1+extra) (if m == "[" then some (f,ts[i].toSite) else subset) next skip)).map Array.toList)
        apply RewriteCells.named h part
        simpa [shape,tail] using process codes path ts (i+1+extra) (if m == "[" then some (f,ts[i].toSite) else subset) next skip valid
  · rw [dif_neg inside, List.drop_eq_nil_of_le (as := ts.toList) (Nat.le_of_not_gt inside)]
    exact .done
termination_by ts.size - i

private def Plain (ts : List Token) :=
  ∀ t ∈ ts, t.text ≠ "::" ∧ t.operandName.text.contains ':' = false

private theorem unwritten (name : String) (n : Nat) (xs : List Token) (h : Plain xs) :
    writtenLabel name n xs = none := by
  match xs with
  | [] | [_] => simp
  | a :: key :: rest =>
    have no := (h a (by simp)).1
    have next := unwritten key.text (n+2) rest (fun _ m => h _ (.tail _ (.tail _ m)))
    simp [no,next]
termination_by xs.length

private theorem unchanged (pre : List Token) (h : Plain xs) :
    RewriteCells reader codes path none pre xs (.ok (pre ++ xs)) := by
  induction xs generalizing pre with
  | nil => simpa using RewriteCells.done (subset:=none) (pre:=pre)
  | cons t xs ih =>
    have no := (h t (by simp)).2
    have tail : Plain xs := fun _ m => h _ (.tail _ m)
    apply RewriteCells.plain
    · simp [reference,label,CodeLabel.joined?,Codes.parts?,Text.scan_contains,guard,failure,no,unwritten _ _ xs tail]
    · simpa using ih (pre ++ [t]) tail

theorem resolveWith_iff (codes : Codes) (ts : Array Token) (reader : Option ColumnReader) :
    (codes.resolveWith path ts reader).map Array.toList = result ↔ RewriteCells reader codes path none [] ts.toList result := by
  have parsed : RewriteCells reader codes path none [] ts.toList ((codes.resolveWith path ts reader).map Array.toList) := by
    unfold Codes.resolveWith Codes.bindReferences
    split
    · exact process codes path ts 0 none #[] 0 (.inl rfl)
    · rename_i h
      apply unchanged []
      intro t m
      obtain ⟨i,live,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp m)
      simp [Array.any_eq_true] at h
      exact h i live
  exact ⟨fun eq => eq ▸ parsed, RewriteCells.unique parsed⟩

theorem resolve_iff (codes : Codes) (ts : Array Token) :
    (codes.resolve path ts).map Array.toList = result ↔ Rewrite codes path [] ts.toList result :=
  resolveWith_iff codes ts none

end ViveProofs.Codes
