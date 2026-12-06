-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Statements
import ViveProofs.Parser.Layout.Transform
import ViveProofs.Parser.Layout.Calls.Preservation
import ViveProofs.Grammar.Lexer.Silent
import ViveProofs.Parser.Layout.Static.Sites
import ViveProofs.Parser.Layout.Static.Levels
import ViveProofs.Parser.Layout.Static.Total

/-! The two ways to author a logical body. An indented source string
    supplies the exact mixed scalar scan. An inline header supplies its
    original expression tokens and an implicit return where required.
    Both pass through place-call and static expansion before layout. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Vive.Surface.Frame.Logical (Header prepareBody placeCalls expandStatic markedInputs)

/-- An inline returned value is marked at the first expression token. -/
def inlineBody (h : Header) :=
  let first := h.expression[0]!
  let ret := if first.text == "if" || h.outputs.isEmpty then [] else [first.toSite.token "return"]
  ret ++ h.expression.toList ++ [first.toSite.token "<eof>"]

inductive Input (h : Header) (path source : String) (firstLine : Nat) : Array Token → Prop
  | physical (whole : h.expression.isEmpty = true) (tokens : Array Token)
      (read : Grammar.Lexer.Scan true path (.atPosition firstLine 1) source.toList (.ok tokens.toList)) :
      Input h path source firstLine tokens
  | inline (whole : h.expression.isEmpty ≠ true) (trivia : Grammar.Lexer.Silent true source.toList) :
      Input h path source firstLine (inlineBody h).toArray

theorem Input.marker (h : Input header path source firstLine raw) : EndMarker raw := by
  cases h with
  | physical _ _ read => exact (mixed_terminal (Grammar.Lexer.lexMixed_ok_iff.mpr read)).last
  | inline =>
    unfold EndMarker
    rw [←Array.getLast?_toList]
    simp [inlineBody,Site.token]

namespace CodeScope
open Frame.Logical.CodeScope Static

/-- Insertion preserves the source location of each colon and the terminal marker. -/
private theorem emitted (family : String) (ts out : Array Token) (i : Nat)
    (nonempty : 0 < ts.size) (prior : Traced ts.toList out.toList) :
    Traced ts.toList (qualify family ts i out).toList ∧ (qualify family ts i out).back? = ts.back? := by
  rw [qualify]
  split
  · rename_i h
    have mem : ts[i] ∈ ts.toList := Array.mem_toList_iff.mpr (Array.getElem_mem (by omega))
    have mark : Origin ts.toList (ts[i].toSite.token family) := ⟨_,mem,rfl,rfl,Nat.le_refl _,.inr rfl⟩
    have keep : Origin ts.toList ts[i] := ⟨_,mem,.refl⟩
    apply emitted family ts _ (i+1) nonempty
    split
    · simp only [Array.push_toList]
      exact (prior.append (by simpa [Traced] using mark)).append (by simpa [Traced] using keep)
    · simpa only [Array.push_toList] using prior.append (ys := [ts[i]]) (by simpa [Traced] using keep)
  · have last : ts.size-1 < ts.size := by omega
    have mem : ts[ts.size-1] ∈ ts.toList := Array.mem_toList_iff.mpr (Array.getElem_mem last)
    have keep : Origin ts.toList ts[ts.size-1] := ⟨_,mem,.refl⟩
    simp only [Array.push_toList,Array.back?_push,Array.back!,getElem!_pos ts (ts.size-1) last]
    exact ⟨prior.append (by simpa [Traced] using keep),by simp [Array.back?,last]⟩
termination_by ts.size-i

theorem sites (ok : Frame.Logical.CodeScope.read path raw codes = .ok result) :
    Traced raw.toList result.toList ∧ result.back? = raw.back? := by
  unfold Frame.Logical.CodeScope.read at ok
  split at ok
  · split at ok
    · split at ok
      · contradiction
      split at ok
      · contradiction
      cases ok
      exact emitted _ _ _ _ (by omega) (by simp [Traced])
    · cases ok; exact ⟨.refl,rfl⟩
  · cases ok; exact ⟨.refl,rfl⟩
theorem error (fail : Frame.Logical.CodeScope.read path raw codes = .error msg) :
    Total.Diagnostic path msg := by
  unfold Frame.Logical.CodeScope.read at fail
  repeat' first | split at fail | contradiction
  all_goals
    cases fail
    exact ⟨_, "S_SYNTAX", _, by simp [Total.Code], rfl⟩
end CodeScope

/-- Both authored forms supply the terminal marker for static expansion.
    Errors in the local default or a static directive keep the source path. -/
theorem Input.outcomes {codes : Frame.Family.Scope} (h : Input header path source firstLine raw) :
    (∃ msg, Frame.Logical.CodeScope.read path raw codes.codes = .error msg ∧ Total.Diagnostic path msg) ∨
    (∃ body, Frame.Logical.CodeScope.read path raw codes.codes = .ok body ∧
      ((∃ out, Static.Expansion codes path (placeCalls body) out) ∨
       (∃ msg, expandStatic codes path (placeCalls body) = .error msg ∧ Total.Diagnostic path msg))) := by
  cases e : Frame.Logical.CodeScope.read path raw codes.codes with
  | error msg => exact .inl ⟨msg,rfl,CodeScope.error e⟩
  | ok body =>
    refine .inr ⟨body,rfl,Static.results ?_⟩
    unfold EndMarker
    rw [Calls.terminal,(CodeScope.sites e).2]
    exact h.marker

def Prepared (path : String) (codes : Frame.Family.Scope) (raw result : Array Token) :=
  ∃ (body placed expanded : Array Token), Frame.Logical.CodeScope.read path raw codes.codes = .ok body ∧
    Calls.Expansion body 0 placed.toList ∧
    Static.Expansion codes path placed expanded ∧ Braced path (markedInputs expanded) codes.codes result

theorem prepare_iff : prepareBody path raw codes = .ok result ↔ Prepared path codes raw result := by
  simp only [prepareBody,bind_result,read_iff,Prepared,←Calls.place_iff,←Static.expand_iff]
  simp

private theorem locations (ts : Array Token) : Static.Traced ts.toList (placeCalls ts).toList := by
  intro t mem
  rcases (Calls.preservation ts).member mem with existing | ⟨i,live,w,_,rfl⟩
  · exact ⟨t,existing,.refl⟩
  · have hit : ts[i]! ∈ ts.toList := by
      rw [Array.mem_toList_iff,getElem!_pos ts i live]
      exact Array.getElem_mem live
    exact ⟨_,hit,rfl,rfl,Nat.le_refl _,.inr rfl⟩

namespace Arguments
open Frame.Logical.Arguments Static

/-- Only a separator and an inherited mode can precede the original place.
    Both carry its location, even when the place came from a static row. -/
private theorem written (h : Traced source out.toList) (hit : t ∈ source) :
    Traced source (write t mode out).toList ∧ (write t mode out).back? = some t := by
  have keep : Origin source t := ⟨_, hit, .refl⟩
  have mark (w) : Origin source (t.toSite.token w) := ⟨_,hit,rfl,rfl,Nat.le_refl _,.inr rfl⟩
  cases mode <;> simp only [write,Array.push_toList,Array.back?_push]
  · exact ⟨h.append (by simpa [Traced] using keep), trivial⟩
  · exact ⟨((h.append (by simpa [Traced] using mark ",")).append
      (by simpa [Traced] using mark _)).append (by simpa [Traced] using keep), trivial⟩

private theorem traced (st : Traced source out.toList) (input : ts ⊆ source) :
    Traced source (expand ts out prev s outer).toList ∧
      (expand ts out prev s outer).back? = (ts.getLast? <|> out.back?) := by
  induction ts generalizing out prev s outer with
  | nil => exact ⟨st, rfl⟩
  | cons t ts ih =>
    let next := enter prev t.text s outer
    obtain ⟨more,last⟩ := written (mode := next.2.2) st (input (List.mem_cons_self ..))
    obtain ⟨all,end_⟩ := ih (prev := t.text) (s := next.1) (outer := next.2.1) more (fun _ m => input (List.mem_cons_of_mem _ m))
    refine ⟨all,?_⟩
    rw [expand,end_,last]
    cases ts <;> simp [List.getLast?_cons]

theorem marked (ts : Array Token) :
    Traced ts.toList (markedInputs ts).toList ∧ (markedInputs ts).back? = ts.back? := by
  unfold markedInputs
  split
  · simpa [Array.emptyWithCapacity_eq] using traced (prev := "") (s := {}) (outer := []) (out := Array.emptyWithCapacity ts.size)
      (by simp [Array.emptyWithCapacity_eq,Traced]) (List.Subset.refl ts.toList)
  · exact ⟨Traced.refl, rfl⟩

end Arguments


/-- Every token reaching offside layout has an authored site in the
    physical or inline input, including copies and inserted delimiters. -/
theorem Prepared.sites (h : Prepared path codes raw result) :
    ∃ expanded, Static.Traced raw.toList expanded.toList ∧ expanded.back? = raw.back? ∧
      Braced path expanded codes.codes result := by
  obtain ⟨body,placed,ts,scope,calls,sel,braced⟩ := h
  rw [←Calls.place_iff.mpr calls] at sel
  obtain ⟨origins,marker⟩ := CodeScope.sites scope
  obtain ⟨sites,last⟩ := Arguments.marked ts
  exact ⟨_,((origins.trans (locations body)).trans sel.all).trans sites,
    last.trans (sel.terminal.trans ((Calls.terminal body).trans marker)),braced⟩

theorem expression_iff (h : Header) : h.expressionBody path codes = .ok result ↔
    Prepared path codes (inlineBody h).toArray result := by
  let site := h.expression[0]!.toSite
  let ts := if h.expression[0]!.text == "if" || h.outputs.isEmpty then h.expression else #[site.token "return"] ++ h.expression
  have same : (ts.push (site.token "<eof>")).toList = inlineBody h := by
    unfold ts inlineBody site
    dsimp only
    split <;> simp_all
  change prepareBody path (ts.push (site.token "<eof>")) codes = .ok result ↔ _
  rw [←same,prepare_iff]

/-- The selected authored tokens yield exactly this located,
    braced sequence after preprocessing and offside expansion. -/
def Body (h : Header) (path source : String) (firstLine : Nat) (codes : Frame.Family.Scope) (tokens : Array Token) :=
  ∃ raw, Input h path source firstLine raw ∧ Prepared path codes raw tokens

theorem inline_iff (h : Header) (ne : h.expression.isEmpty ≠ true) :
    h.body path source firstLine codes = .ok out ↔ Grammar.Lexer.Silent true source.toList ∧
      Prepared path codes (inlineBody h).toArray out := by
  simp only [Frame.Logical.Header.body,if_neg ne,bind_result,←expression_iff]
  constructor
  · rintro ⟨ts,scan,body⟩
    split at body
    · contradiction
    · rename_i few; exact ⟨Grammar.Lexer.silent_iff.mp ⟨ts,scan,by omega⟩,body⟩
  · rintro ⟨silent_,body⟩
    obtain ⟨ts,scan,few⟩ := (Grammar.Lexer.silent_iff (path:=path) (line:=firstLine)).mpr silent_
    exact ⟨ts,scan,by simpa [Nat.not_lt.mpr few] using body⟩

theorem extra_after_inline {source : String} (h : Header) (inline_ : h.expression.isEmpty ≠ true)
    (scan : Grammar.Lexer.Scan true path (.atPosition firstLine 1) source.toList (.ok (x::y::rest))) :
    Grammar.Lexer.Located true (.atPosition firstLine 1) source.toList x ∧
      h.body path source firstLine codes = failAt path x.toSite "S_SYNTAX" "unexpected indented text after an inline body" := by
  have loc := scan.locations
  have found := (loc.tokens.2 x (by simp)).2
  have read : lexFrame path source firstLine = .ok (x::y::rest).toArray := Grammar.Lexer.lexMixed_ok_iff.mpr scan
  refine ⟨found,?_⟩
  rw [Frame.Logical.Header.body,read]
  simp [bind,Except.bind,inline_]

theorem malformed_body {source : String} (h : Header)
    (scan : Grammar.Lexer.Scan true path (.atPosition firstLine 1) source.toList (.error msg)) :
    h.body path source firstLine codes = .error msg := by
  have read : lexFrame path source firstLine = .error msg := Grammar.Lexer.lexMixed_error_iff.mpr scan
  rw [Frame.Logical.Header.body,read]
  rfl

theorem body_iff (h : Header) : h.body path source firstLine codes = .ok result ↔
    Body h path source firstLine codes result := by
  unfold Body
  by_cases empty : h.expression.isEmpty = true
  · simp only [Frame.Logical.Header.body,if_pos empty,bind_result,lexFrame,Grammar.Lexer.lexMixed_ok_iff,prepare_iff]
    constructor
    · rintro ⟨ts,read,prepared⟩
      exact ⟨ts,.physical empty ts read,prepared⟩
    · rintro ⟨ts,read,prepared⟩
      cases read with
      | physical _ _ read => exact ⟨ts,read,prepared⟩
      | inline ne => contradiction
  · rw [inline_iff h empty]
    constructor
    · rintro ⟨trivia,done⟩; exact ⟨_,.inline empty trivia,done⟩
    · rintro ⟨ts,read,prepared⟩
      cases read with
      | physical e _ _ => contradiction
      | inline _ trivia => exact ⟨trivia,prepared⟩

/-- Association of the logical output names with the declaration
    whose physical/inline body was selected. -/
theorem exit_names (h : Header) (read : h.exits arithmetic scopeName = .ok exits) :
    exits.declaration = h.declaration.header ∧ exits.success = h.outputs.map (·.name) ∧
      exits.failure = h.failure ∧ exits.qualifier = scopeName ∧
      exits.arithmetic = h.declaration.wordArithmetic.getD arithmetic := by
  unfold Frame.Logical.Header.exits at read
  dsimp only at read
  split at read <;> simp only [bind_result,pure,Except.pure,Except.ok.injEq] at read
  · obtain ⟨_,_,_,_,rfl⟩ := read
    simp
  · obtain ⟨_,_,rfl⟩ := read
    simp

/-- Formal aliases flattened from the groups in the declared frame. -/
def groups (h : Header) (places : Std.HashMap String (List Vive.Source.Formal)) :=
  h.declaration.procedure.get!.frame.entry.flatMap fun field => match field with
  | .group marker => places.getD ((marker.drop 1).splitOn ".").head! []
  | _ => []

theorem lower_iff :
    Frame.Logical.lower path file h source firstLine shapes calls places defaults arithmetic tables scopeName codes = .ok ds ↔
      ∃ exits tokens, h.exits arithmetic scopeName = .ok exits ∧ Body h path source firstLine { codes, fields? := shapes.product? } tokens ∧
        Frame.lower path file h.declaration tokens (some exits) shapes calls (groups h places) defaults tables codes = .ok ds := by
  simp only [Frame.Logical.lower,bind_result,body_iff,groups]
  constructor
  · rintro ⟨x,a,t,b,c⟩; exact ⟨x,t,a,b,c⟩
  · rintro ⟨x,t,a,b,c⟩; exact ⟨x,a,t,b,c⟩

end ViveProofs.Parser.Layout
