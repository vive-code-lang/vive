-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Statements
import ViveProofs.Parser.Layout.ColumnTest
import ViveProofs.Parser.Layout.StaticWord
import ViveProofs.Parser.Layout.Separators
import ViveProofs.Parser.Layout.Transform
import ViveProofs.Parser.Layout.Marks
import ViveProofs.Parser.Layout.Template.Paths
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
open Vive.Surface.Frame.Logical (Header prepareBody placeCalls expandStatic markedInputs privateTokens)

/-- An inline returned value is marked at the first expression token. -/
def inlineBody (h : Header) :=
  let first := h.expression[0]!
  [first.toSite.token "return"] ++ h.expression.toList ++ [first.toSite.token "<eof>"]

inductive Input (h : Header) (path source : String) (firstLine : Nat) (sites : Array Frame.RowOrigin) : Array Token → Prop
  | physical (whole : h.expression.isEmpty = true) (tokens : Array Token)
      (read : Grammar.Lexer.Scan path (.atPosition firstLine 1) source.toList (.ok tokens.toList))
      : Input h path source firstLine sites (privateTokens sites tokens)
  | inline (whole : h.expression.isEmpty ≠ true) (trivia : Grammar.Lexer.Silent source.toList) :
      Input h path source firstLine sites (inlineBody h).toArray

theorem Input.marker (h : Input header path source firstLine sites raw) : EndMarker raw := by
  cases h with
  | physical _ _ read =>
    exact Marks.marker (lex_terminal (Grammar.Lexer.lex_ok_iff.mpr read)).last
  | inline =>
    unfold EndMarker
    rw [←Array.getLast?_toList]
    simp only [List.toList_toArray,inlineBody,List.getLast?_append]
    simp [Site.token]

namespace CodeScope
open Frame.Logical.CodeScope Static

/-- Joined names and inserted commas retain the operator site and final marker. -/
private theorem emitted (edit : Nat → Except String Spelling) (ts out : Array Token) (i : Nat)
    (nonempty : 0 < ts.size) (prior : Traced ts.toList out.toList)
    (ok : spell edit ts i out depth = .ok result) :
    Traced ts.toList result.toList ∧ result.back? = ts.back? := by
  rw [spell] at ok
  split at ok
  · rename_i h
    have mem : ts[i] ∈ ts.toList := Array.mem_toList_iff.mpr (Array.getElem_mem (by omega))
    have mark (name) : Origin ts.toList (ts[i].toSite.token name) := ⟨_,mem,rfl,rfl,Nat.le_refl _,.inr rfl⟩
    have keep : Origin ts.toList ts[i] := ⟨_,mem,.refl⟩
    dsimp only at ok
    split at ok
    · contradiction
    · apply emitted edit ts _ (i+1) nonempty _ ok
      simpa only [Array.push_toList] using prior.append (ys := [ts[i]]) (by simpa [Traced] using keep)
    · apply emitted edit ts _ (i+1) nonempty _ ok
      simp only [Array.push_toList]
      exact (prior.append (by simpa [Traced] using mark ",")).append (by simpa [Traced] using keep)
    · rename_i word extra _
      split at ok <;> try contradiction
      apply emitted edit ts _ (i+1+extra) nonempty _ ok
      simp only [Array.push_toList]
      exact prior.append (by
        simp [Traced]
        exact ⟨_,mem,rfl,rfl,Nat.le_refl _,.inr rfl⟩)
  · cases ok
    exact Traced.finish nonempty prior
termination_by ts.size-i

private theorem applied (ok : Frame.Logical.CodeScope.apply path raw active edit = .ok result) :
    Traced raw.toList result.toList ∧ result.back? = raw.back? := by
  unfold Frame.Logical.CodeScope.apply at ok
  split at ok
  · cases ok
    exact ⟨.refl,rfl⟩
  · rename_i live
    simp only [Bool.or_eq_true,not_or,Array.isEmpty,decide_eq_true_eq] at live
    cases e : spell edit raw 0 #[] with
    | error issue => cases issue; simp [atPath,e,failAt] at ok
    | ok ts =>
      simp only [e,atPath,Except.ok.injEq] at ok
      subst ts
      exact emitted _ raw #[] _ (by omega) (by simp [Traced]) e

theorem sites (ok : Frame.Logical.CodeScope.prepare path raw = .ok result) :
    Traced raw.toList result.toList ∧ result.back? = raw.back? := applied ok

theorem resolved (ok : Frame.Logical.CodeScope.resolve path codes ts = .ok result) :
    Traced ts.toList result.toList ∧ result.back? = ts.back? := applied ok

private theorem diagnostic (fail : atPath path (r : Except Issue α) = .error msg) :
    Total.Diagnostic path msg := by
  unfold atPath at fail
  split at fail
  · cases fail
    exact ⟨_, "S_SYNTAX", _, by simp [Total.Code], rfl⟩
  · contradiction

theorem invalid (fail : Frame.Logical.CodeScope.apply path raw active edit = .error msg) :
    Total.Diagnostic path msg := by
  unfold Frame.Logical.CodeScope.apply at fail
  split at fail
  · contradiction
  · exact diagnostic fail

theorem rejected (fail : Frame.Logical.CodeScope.resolve path codes ts = .error msg) :
    Total.Diagnostic path msg := invalid fail

theorem error (fail : Frame.Logical.CodeScope.prepare path raw = .error msg) :
    Total.Diagnostic path msg := invalid fail

end CodeScope

namespace InputGroup
open Frame.Logical.InputGroup Static

def Invalid (path : String) (ts : Array Token) (msg : String) :=
  ∃ t ∈ ts.toList, ∃ detail, failAt (α := Unit) path t.toSite "S_SIGNATURE" detail = .error msg

private def Result (path : String) (ts : Array Token) : Except String (Array Token) → Prop
  | .ok result => Traced ts.toList result.toList ∧ result.back? = ts.back?
  | .error msg => Invalid path ts msg

private theorem emitted (path : String) (available : Token → Bool) (inputs : Nat → Vive.Source.InputGroups) (ts out : Array Token)
    (i : Nat) (nonempty : 0 < ts.size) (prior : Traced ts.toList out.toList) :
    Result path ts (write path available inputs ts i out depth) := by
  rw [write]
  split
  · rename_i h
    have mem : ts[i] ∈ ts.toList := Array.mem_toList_iff.mpr (Array.getElem_mem (by omega))
    have push (t) (loc : Located ts[i] t) : Traced ts.toList (out.push t).toList := by
      rw [Array.push_toList]
      exact prior.append (Traced.cons ⟨_,mem,loc⟩ (by simp [Traced]))
    have next := emitted (depth:=Frame.Logical.Rows.depthAfter ts[i].text depth) path available inputs ts _ (i+1) nonempty (push _ .refl)
    dsimp only
    simp only [pure_bind,bind_pure]
    generalize (if i == 0 then "" else ts[i-1]!.text) = prev
    split
    · split
      · split
        · rename_i name key stop _
          split
          · split
            · exact emitted path available inputs ts _ (max stop (i+1)) nonempty (push _ ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩)
            · exact emitted path available inputs ts _ (max stop (i+1)) nonempty (push _ ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩)
          · exact ⟨_,mem,_,rfl⟩
        · split
          · exact emitted path available inputs ts _ (i+1) nonempty (push _ ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩)
          · exact next
      · exact next
    · exact next
  · exact Traced.finish nonempty prior
termination_by ts.size-i
decreasing_by all_goals omega

private theorem applied (path : String) (inputs : Header) (ts : Array Token) (normalized : Bool) (available : Token → Bool) :
    Result path ts (Frame.Logical.InputGroup.bind path inputs ts normalized available) := by
  unfold Frame.Logical.InputGroup.bind
  split
  · exact ⟨.refl,rfl⟩
  · rename_i live
    simp only [Array.isEmpty,Bool.or_eq_true,decide_eq_true_eq,not_or] at live
    have run (contexts : Nat → Vive.Source.InputGroups) : Result path ts
        (write path available contexts ts 0 (Array.mkEmpty ts.size)) :=
      emitted path available contexts ts _ 0 (by omega) (by change Traced ts.toList []; simp [Traced])
    split <;> exact run _

theorem sites {available : Token → Bool} (ok : Frame.Logical.InputGroup.bind path inputs ts normalized available = .ok out) :
    Traced ts.toList out.toList ∧ out.back? = ts.back? := by
  have h := applied path inputs ts normalized available
  rw [ok] at h
  exact h

end InputGroup

/-- Both authored forms supply the terminal marker for static expansion.
    Errors in a default, a static directive or a substituted name keep the path. -/
theorem Input.outcomes {codes : Frame.Family.Scope} (h : Input header path source firstLine sites raw) :
    (∃ msg, Frame.Logical.CodeScope.prepare path raw = .error msg ∧ Total.Diagnostic path msg) ∨
    (∃ bound, Frame.Logical.CodeScope.prepare path raw = .ok bound ∧
      ((∃ out, Static.Expansion codes path (placeCalls bound) out ∧
         ((∃ selected, Frame.Logical.InputGroup.bind path header (Frame.selectPaths out) false (Frame.Logical.InputGroup.available codes.sites) = .ok selected ∧
            ((∃ ts, Frame.Logical.CodeScope.resolve path codes.codes selected = .ok ts) ∨
             (∃ msg, Frame.Logical.CodeScope.resolve path codes.codes selected = .error msg ∧ Total.Diagnostic path msg))) ∨
          (∃ msg, Frame.Logical.InputGroup.bind path header (Frame.selectPaths out) false (Frame.Logical.InputGroup.available codes.sites) = .error msg ∧
            InputGroup.Invalid path (Frame.selectPaths out) msg))) ∨
       (∃ msg, expandStatic codes path (placeCalls bound) = .error msg ∧ Total.Diagnostic path msg))) := by
  cases e : Frame.Logical.CodeScope.prepare path raw with
  | error msg => exact .inl ⟨msg,rfl,CodeScope.error e⟩
  | ok bound =>
    have marker : EndMarker (placeCalls bound) := by
      unfold EndMarker
      rw [Calls.terminal,(CodeScope.sites e).2]
      exact h.marker
    refine .inr ⟨bound,rfl,?_⟩
    rcases Static.results (codes := codes) (path := path) marker with ⟨ts,exp⟩ | err
    · refine .inl ⟨ts,exp,?_⟩
      cases g : Frame.Logical.InputGroup.bind path header (Frame.selectPaths ts) false (Frame.Logical.InputGroup.available codes.sites) with
      | error msg =>
        have bad := InputGroup.applied path header (Frame.selectPaths ts) false (Frame.Logical.InputGroup.available codes.sites)
        rw [g] at bad
        exact .inr ⟨msg,rfl,bad⟩
      | ok selected =>
        refine .inl ⟨selected,rfl,?_⟩
        cases r : Frame.Logical.CodeScope.resolve path codes.codes selected with
        | ok body => exact .inl ⟨body,rfl⟩
        | error msg => exact .inr ⟨msg,rfl,CodeScope.rejected r⟩
    · exact .inr err

theorem normalized : Frame.Logical.normalizeBody path ts = .ok out ↔
    ∃ folded, ColumnTest.Walk path ts 0 0 #[] folded ∧ Frame.Logical.Updates.expand path folded = .ok out := by
  simp only [Frame.Logical.normalizeBody,bind_result,ColumnTest.expansion]

def WrittenBody (path : String) (input : Array Token) (codes : Frame.Family.Scope) (result : Array Token) :=
  ∃ tokens, DelimitedBody path input codes.codes tokens ∧ Frame.Logical.normalizeBody path tokens = .ok result

def Prepared (path : String) (codes : Frame.Family.Scope) (raw result : Array Token) (inputs : Header) :=
  ∃ bound placed expanded grouped resolved, Frame.Logical.CodeScope.prepare path raw = .ok bound ∧
    Calls.Expansion bound 0 (placed : Array Token).toList ∧
    Static.Expansion codes path placed expanded ∧
    Frame.Logical.InputGroup.bind path inputs (Frame.selectPaths expanded) false (Frame.Logical.InputGroup.available codes.sites) = .ok grouped ∧
    Frame.Logical.CodeScope.resolve path codes.codes grouped = .ok resolved ∧
    WrittenBody path (markedInputs resolved) codes result

theorem prepare_iff : prepareBody path raw codes inputs = .ok result ↔ Prepared path codes raw result inputs := by
  simp only [prepareBody,bind_assoc,pure_bind,bind_result,read_iff,Prepared,WrittenBody,←Calls.place_iff,←Static.expand_iff]
  simp [and_assoc,exists_and_left]

namespace Arguments
open Static

/-- Every inserted marker carries the next operand's site. -/
theorem marked (ts : Array Token) :
    Traced ts.toList (markedInputs ts).toList ∧ (markedInputs ts).back? = ts.back? := by
  have h := Separators.marked ts
  constructor
  · intro t mem
    rcases h.member mem with original | ⟨source,hit,_,_,rfl⟩
    · exact ⟨t,original,.refl⟩
    · exact ⟨source,hit,rfl,rfl,Nat.le_refl _,.inr rfl⟩
  · simpa using h.last

end Arguments

private theorem selected_site (part : Template.Selector.Selected t u) : Static.Located t u := by
  obtain ⟨site,role,_⟩ := part
  refine ⟨by rw [site],by rw [site],by simp [site],?_⟩
  rcases role with same | ⟨ty,typed⟩
  · exact .inl (by simp [Token.constructorName,same])
  · exact .inr (by simp [Token.constructorName,typed])

private theorem selector_site (mem : u ∈ Frame.selectorParts t) : Static.Located t u := by
  rcases Template.Selector.part mem with plain | ⟨_,_,site,_,key⟩
  · exact selected_site plain
  · refine Static.Located.trans ?_ (selected_site key)
    exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩

private theorem selection_sites (ts : Array Token) :
    Static.Traced ts.toList (Frame.selectPaths ts).toList ∧ (Frame.selectPaths ts).back? = ts.back? := by
  unfold Frame.selectPaths
  split
  · cases back : ts.back? with
    | none => exact ⟨.refl,back⟩
    | some marker =>
      obtain ⟨xs,rfl⟩ := Array.back?_eq_some_iff.mp back
      constructor
      · intro t hit
        simp only [Array.pop_push,Array.push_toList,Template.Selector.split_order,List.mem_append,List.mem_singleton] at hit
        rcases hit with h | rfl
        · obtain ⟨s,mem,part⟩ := List.mem_flatMap.mp h
          exact ⟨s,by simp [mem],selector_site part⟩
        · exact ⟨_,by simp,.refl⟩
      · simp
  · exact ⟨.refl,rfl⟩

/-- Every token reaching offside layout has an authored site in the
    physical or inline input, including copies and inserted delimiters. -/
theorem Prepared.sites (h : Prepared path codes raw result inputs) :
    ∃ expanded, Static.Traced raw.toList expanded.toList ∧ expanded.back? = raw.back? ∧
      WrittenBody path expanded codes result := by
  obtain ⟨body,placed,ts,_,words,scope,calls,sel,group,resolve,normalized⟩ := h
  rw [←Calls.place_iff.mpr calls] at sel
  obtain ⟨origins,marker⟩ := CodeScope.sites scope
  obtain ⟨selected,suffix⟩ := selection_sites ts
  obtain ⟨members,ending⟩ := InputGroup.sites group
  obtain ⟨matched,before⟩ := CodeScope.resolved resolve
  obtain ⟨sites,last⟩ := Arguments.marked words
  exact ⟨_,((((origins.trans (Calls.locations body)).trans sel.all).trans (selected.trans members)).trans matched).trans sites,
    ((last.trans before).trans (ending.trans suffix)).trans (sel.terminal.trans ((Calls.terminal body).trans marker)),normalized⟩

theorem expression_iff (h : Header) : h.expressionBody path codes = .ok result ↔
    Prepared path codes (inlineBody h).toArray result h := by
  let site := h.expression[0]!.toSite
  let ts := #[site.token "return"] ++ h.expression
  have same : (ts.push (site.token "<eof>")).toList = inlineBody h := by
    simp [ts,inlineBody,site]
  change prepareBody path (ts.push (site.token "<eof>")) codes h = .ok result ↔ _
  rw [←same,prepare_iff]

/-- The selected authored tokens yield exactly this located,
    normalized sequence after preprocessing and offside expansion. -/
def Body (h : Header) (path source : String) (firstLine : Nat) (codes : Frame.Family.Scope)
    (sites : Array Frame.RowOrigin) (tokens : Array Token) :=
  ∃ raw, Input h path source firstLine sites raw ∧ Prepared path (Frame.Logical.bodyTables codes sites) raw tokens h

theorem inline_iff (h : Header) (ne : h.expression.isEmpty ≠ true) :
    h.body path source firstLine codes sites = .ok out ↔ Grammar.Lexer.Silent source.toList ∧
      Prepared path (Frame.Logical.bodyTables codes sites) (inlineBody h).toArray out h := by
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
    (scan : Grammar.Lexer.Scan path (.atPosition firstLine 1) source.toList (.ok (x::y::rest))) :
    Grammar.Lexer.Located (.atPosition firstLine 1) source.toList x ∧
      h.body path source firstLine codes sites = failAt path x.toSite "S_SYNTAX" "unexpected indented text after an inline body" := by
  have loc := scan.locations
  have found := (loc.tokens.2 x (by simp)).2
  have read : lex path source firstLine = .ok (x::y::rest).toArray := Grammar.Lexer.lex_ok_iff.mpr scan
  refine ⟨found,?_⟩
  rw [Frame.Logical.Header.body,read]
  simp [bind,Except.bind,inline_]

theorem malformed_body {source : String} (h : Header)
    (scan : Grammar.Lexer.Scan path (.atPosition firstLine 1) source.toList (.error msg)) :
    h.body path source firstLine codes sites = .error msg := by
  have read : lex path source firstLine = .error msg := Grammar.Lexer.lex_error_iff.mpr scan
  rw [Frame.Logical.Header.body,read]
  rfl

theorem body_iff (h : Header) : h.body path source firstLine codes sites = .ok result ↔
    Body h path source firstLine codes sites result := by
  unfold Body
  by_cases empty : h.expression.isEmpty = true
  · simp only [Frame.Logical.Header.body,if_pos empty,bind_result,Grammar.Lexer.lex_ok_iff,prepare_iff]
    constructor
    · rintro ⟨ts,read,prepared⟩
      exact ⟨_,.physical empty ts read,prepared⟩
    · rintro ⟨ts,read,prepared⟩
      cases read with
      | physical _ raw read => exact ⟨raw,read,prepared⟩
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
theorem exit_names (h : Header) (read : h.exits arithmetic scopeName = exits) :
    exits.declaration = h.declaration.header ∧ exits.success = h.outputs.map (·.name) ∧
      exits.failure = h.failure ∧ exits.qualifier = scopeName ∧
      exits.arithmetic = h.declaration.wordArithmetic.getD arithmetic := by
  cases read
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Formal aliases flattened from the groups in the declared frame. -/
def groups (h : Header) (places : String → List Vive.Source.Formal) :=
  h.declaration.procedure.get!.frame.entry.flatMap fun field => match field with
  | .group marker => places marker
  | _ => []

theorem lower_iff :
    Frame.Logical.lower path file h source firstLine shapes calls places tables codes sites = .ok ds ↔
      let scope := h.collections codes shapes (Frame.Logical.bodyCalls calls sites)
      ∃ tokens, Body h path source firstLine scope sites tokens ∧
        Frame.lower path file h.declaration ⟨tokens,h.exits⟩ shapes
          (Frame.Logical.bodyCalls calls sites) (groups h places) h.headers.defaults.forBody tables scope.codes = .ok ds := by
  simp only [Frame.Logical.lower,bind_result,body_iff,groups]
  rfl

/- Unchanged resolved codes can be replayed with the same lexical
   type environment, even if a preceding layout supplied more shapes. -/
theorem reuse_codes (h : Header) (codes : Frame.Codes) (a b : Frame.RecordShapes)
    (calls : Frame.Callables) (types names : Frame.TypeNames) :
    h.collections (h.collections codes a calls types names).codes b calls types {} =
      h.collections codes b calls types names := by
  unfold Frame.Logical.Header.collections
  cases empty : calls.definitions.isEmpty <;>
    simp only [empty, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Static queries cannot inspect a parameter in its declaring scope.
    A nominal supplied from a different scope keeps its own lookup. -/
theorem static_parameter {h : Header} {calls : Frame.Callables} {name : String} (bound : h.binders.lookup name = some decl)
    (plain : name.endsWith ">" = false) :
    let scope := h.collections codes shapes calls types names
    scope.typeAt? site name role = if Frame.sameScope calls.bodySites decl site then none else
      Frame.StaticWord.resolve types scope.codes.definition? calls.contains (fun _ _ => none) site name role := by
  cases same : Frame.sameScope calls.bodySites decl site <;>
    simp [Frame.Logical.Header.collections,Frame.StaticWord.resolve,Frame.TypeNames.headAt?,plain,bound,same,guard]

theorem static_fields {h : Header} {calls : Frame.Callables} {name : String} (bound : h.binders.lookup name = some decl)
    (same : Frame.sameScope calls.bodySites decl site) (plain : name.endsWith ">" = false) :
    ((h.collections codes shapes calls types names).atSite site).fields? name = none := by
  have body : (h.collections codes shapes calls types names).bindings? = none := rfl
  simp [Frame.Family.Scope.fields?,Frame.Family.Scope.atSite,body,static_parameter bound plain,same]

theorem member_parameter {calls : Frame.Callables} {name : String} (has : name ∈ calls.parameters)
    (bound : calls.typeAt? site name = some name) (plain : name.endsWith ">" = false) :
    (calls.memberScope shapes local_ wrapping).typeAt? site name .conversion = none := by
  simp [Frame.Callables.memberScope,Frame.StaticWord.Scope.typeAt?,Frame.StaticWord.resolve,
        Frame.TypeNames.headAt?,plain,has,bound,guard]

end ViveProofs.Parser.Layout
