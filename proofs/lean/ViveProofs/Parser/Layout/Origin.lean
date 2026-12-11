-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Statements
import ViveProofs.Parser.Layout.ResultRules
import ViveProofs.Parser.Layout.ColumnTest
import ViveProofs.Parser.Layout.StaticWord
import ViveProofs.Parser.Layout.Transform
import ViveProofs.Parser.Layout.Marks
import ViveProofs.Parser.Layout.Calls.Preservation
import ViveProofs.Grammar.Lexer.Silent
import ViveProofs.Parser.Layout.Static.Sites
import ViveProofs.Parser.Layout.Static.Levels
import ViveProofs.Parser.Layout.Static.Elements

/-! The two ways to author a logical body. An indented source string
    supplies the exact mixed scalar scan. An inline header supplies its
    original expression tokens and an implicit return where required.
    Both pass through place-call and static expansion before layout. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Vive.Surface.Frame.Logical (Header ScopedBody prepareBody placeCalls expandStatic markedInputs privateTokens)

/-- An inline returned value is marked at the first expression token. -/
def inlineBody (h : Header) :=
  let first := h.expression[0]!
  let ret := if first.text == "if" || h.outputs.isEmpty then [] else [first.toSite.token "return"]
  ret ++ h.expression.toList ++ [first.toSite.token "<eof>"]

inductive Input (h : Header) (path source : String) (firstLine : Nat) (sites : Array Frame.RowOrigin) : Array Token → Prop
  | physical (whole : h.expression.isEmpty = true) (tokens : Array Token)
      (read : Grammar.Lexer.Scan true path (.atPosition firstLine 1) source.toList (.ok tokens.toList))
      (marked : Terminal.Indented h (privateTokens sites tokens true) raw) :
      Input h path source firstLine sites raw
  | inline (whole : h.expression.isEmpty ≠ true) (trivia : Grammar.Lexer.Silent true source.toList) :
      Input h path source firstLine sites (inlineBody h).toArray

theorem Input.marker (h : Input header path source firstLine sites raw) : EndMarker raw := by
  cases h with
  | physical _ _ read marked =>
    unfold EndMarker
    rw [marked.sites.2]
    exact Marks.marker (mixed_terminal (Grammar.Lexer.lexMixed_ok_iff.mpr read)).last
  | inline =>
    unfold EndMarker
    rw [←Array.getLast?_toList]
    simp [inlineBody,Site.token]

namespace CodeScope
open Frame.Logical.CodeScope Static

/-- Joined names and inserted qualifiers retain the operator site and final marker. -/
private theorem emitted (edit : Nat → Except String Spelling) (ts out : Array Token) (i : Nat)
    (nonempty : 0 < ts.size) (prior : Traced ts.toList out.toList)
    (ok : spell edit ts i out = .ok result) :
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
    · rename_i name _
      apply emitted edit ts _ (i+1) nonempty _ ok
      simp only [Array.push_toList]
      exact (prior.append (by simpa [Traced] using mark name)).append (by simpa [Traced] using keep)
    · rename_i word extra _
      apply emitted edit ts _ (i+1+extra) nonempty _ ok
      simp only [Array.push_toList]
      exact prior.append (by
        simp [Traced]
        exact ⟨_,mem,rfl,rfl,Nat.le_refl _,.inr rfl⟩)
  · cases ok
    exact Traced.finish nonempty prior
termination_by ts.size-i

private theorem applied (ok : Frame.Logical.CodeScope.apply path raw pos active edit = .ok result) :
    Traced raw.toList result.toList ∧ result.back? = raw.back? := by
  unfold Frame.Logical.CodeScope.apply at ok
  split at ok
  · cases ok
    exact ⟨.refl,rfl⟩
  · rename_i live
    simp only [Bool.or_eq_true,not_or,Array.isEmpty,decide_eq_true_eq] at live
    cases e : spell edit raw pos #[] with
    | error issue => cases issue; simp [atPath,e,failAt] at ok
    | ok ts =>
      simp only [e,atPath,Except.ok.injEq] at ok
      subst ts
      exact emitted _ raw #[] _ (by omega) (by simp [Traced]) e

theorem sites (ok : Frame.Logical.CodeScope.read path raw codes names = .ok result) :
    Traced raw.toList result.2.toList ∧ result.2.back? = raw.back? := by
  simp only [Frame.Logical.CodeScope.read,bind_result] at ok
  obtain ⟨⟨pos,groups⟩,_,ts,pass,out⟩ := ok
  have he : (groups,ts) = result := Except.ok.inj out
  subst result
  by_cases empty : (Frame.Logical.SetList.commas raw).isEmpty = true <;>
    simp [Frame.Logical.CodeScope.prepare,empty] at pass <;> exact applied pass

theorem resolved (ok : Frame.Logical.CodeScope.resolve path groups ts = .ok result) :
    Traced ts.toList result.toList ∧ result.back? = ts.back? := by
  obtain ⟨mid,computed,matched⟩ := (bind_result ..).mp ok
  obtain ⟨digits,first⟩ := applied computed
  obtain ⟨names,last⟩ := applied matched
  exact ⟨digits.trans names,last.trans first⟩

private theorem diagnostic (fail : atPath path (r : Except Issue α) = .error msg) :
    Total.Diagnostic path msg := by
  unfold atPath at fail
  split at fail
  · cases fail
    exact ⟨_, "S_SYNTAX", _, by simp [Total.Code], rfl⟩
  · contradiction

theorem invalid (fail : Frame.Logical.CodeScope.apply path raw pos active edit = .error msg) :
    Total.Diagnostic path msg := by
  unfold Frame.Logical.CodeScope.apply at fail
  split at fail
  · contradiction
  · exact diagnostic fail

theorem rejected (fail : Frame.Logical.CodeScope.resolve path groups ts = .error msg) :
    Total.Diagnostic path msg := by
  unfold Frame.Logical.CodeScope.resolve at fail
  cases h : Frame.Logical.CodeScope.apply path ts 0 (Formula.present ts) (Formula.splice groups ts) with
  | error e =>
    have : e = msg := by simpa [h,bind,Except.bind] using fail
    exact this ▸ invalid h
  | ok mid =>
    simp [h,bind,Except.bind] at fail
    exact invalid fail

theorem error (fail : Frame.Logical.CodeScope.read path raw codes names = .error msg) :
    Total.Diagnostic path msg := by
  unfold Frame.Logical.CodeScope.read at fail
  cases h : atPath path (settings raw codes names) with
  | error e =>
    have : e = msg := by simpa [h,bind,Except.bind,pure,Except.pure] using fail
    exact this ▸ diagnostic h
  | ok pair =>
    obtain ⟨pos,groups⟩ := pair
    cases pass : Frame.Logical.CodeScope.prepare path raw pos groups with
    | ok ts => simp [h,pass,bind,Except.bind,pure,Except.pure] at fail
    | error e =>
      have : e = msg := by simpa [h,pass,bind,Except.bind,pure,Except.pure] using fail
      subst msg
      by_cases empty : (Frame.Logical.SetList.commas raw).isEmpty = true <;>
        simp [Frame.Logical.CodeScope.prepare,empty] at pass <;> exact invalid pass
end CodeScope

namespace InputGroup
open Frame.Logical.InputGroup Static

def Invalid (path : String) (ts : Array Token) (msg : String) :=
  ∃ t ∈ ts.toList, ∃ detail, failAt (α := Unit) path t.toSite "S_SIGNATURE" detail = .error msg

private def Result (path : String) (ts : Array Token) : Except String (Array Token) → Prop
  | .ok result => Traced ts.toList result.toList ∧ result.back? = ts.back?
  | .error msg => Invalid path ts msg

private theorem emitted (path : String) (inputs : Nat → Vive.Source.InputGroups) (ts out : Array Token)
    (i : Nat) (nonempty : 0 < ts.size) (prior : Traced ts.toList out.toList) :
    Result path ts (write path inputs ts i out) := by
  rw [write]
  split
  · rename_i h
    have mem : ts[i] ∈ ts.toList := Array.mem_toList_iff.mpr (Array.getElem_mem (by omega))
    have push (t) (loc : Located ts[i] t) : Traced ts.toList (out.push t).toList := by
      rw [Array.push_toList]
      exact prior.append (Traced.cons ⟨_,mem,loc⟩ (by simp [Traced]))
    have next := emitted path inputs ts _ (i+1) nonempty (push _ .refl)
    dsimp only
    simp only [pure_bind,bind_pure]
    generalize (if i == 0 then "" else ts[i-1]!.text) = prev
    split
    · split
      · split
        · rename_i name key stop _
          split
          · exact emitted path inputs ts _ (max stop (i+1)) nonempty (push _ ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩)
          · exact emitted path inputs ts _ (max stop (i+1)) nonempty (push _ ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩)
        · split
          · split
            · exact ⟨_,mem,_,rfl⟩
            · exact next
          · exact ⟨_,mem,_,rfl⟩
      · split
        · exact ⟨_,mem,_,rfl⟩
        · exact next
    · exact next
  · exact Traced.finish nonempty prior
termination_by ts.size-i
decreasing_by all_goals omega

private theorem applied (path : String) (inputs : Header) (ts : Array Token) (braced := false) :
    Result path ts (Frame.Logical.InputGroup.bind path inputs ts braced) := by
  unfold Frame.Logical.InputGroup.bind
  split
  · exact ⟨.refl,rfl⟩
  · rename_i live
    simp only [Array.isEmpty,decide_eq_true_eq] at live
    have run (contexts : Nat → Vive.Source.InputGroups) : Result path ts
        (write path contexts ts 0 (Array.mkEmpty ts.size)) :=
      emitted path contexts ts _ 0 (by omega) (by change Traced ts.toList []; simp [Traced])
    split
    · exact run _
    · split
      · exact ⟨.refl,rfl⟩
      · exact run _

theorem sites (ok : Frame.Logical.InputGroup.bind path inputs ts braced = .ok out) :
    Traced ts.toList out.toList ∧ out.back? = ts.back? := by
  have h := applied path inputs ts braced
  rw [ok] at h
  exact h

end InputGroup

/-- Both authored forms supply the terminal marker for static expansion.
    Errors in a default, a static directive or a substituted name keep the path. -/
theorem Input.outcomes {codes : Frame.Family.Scope} (h : Input header path source firstLine sites raw) :
    (∃ msg, Frame.Logical.CodeScope.read path raw codes.codes header.codeNames = .error msg ∧ Total.Diagnostic path msg) ∨
    (∃ bound, Frame.Logical.CodeScope.read path raw codes.codes header.codeNames = .ok bound ∧
      ((∃ out, Static.Expansion codes path (placeCalls bound.2) out ∧
         ((∃ selected, Frame.Logical.InputGroup.bind path header (Frame.selectPaths out) = .ok selected ∧
            ((∃ ts, Frame.Logical.CodeScope.resolve path bound.1 selected = .ok ts) ∨
             (∃ msg, Frame.Logical.CodeScope.resolve path bound.1 selected = .error msg ∧ Total.Diagnostic path msg))) ∨
          (∃ msg, Frame.Logical.InputGroup.bind path header (Frame.selectPaths out) = .error msg ∧
            InputGroup.Invalid path (Frame.selectPaths out) msg))) ∨
       (∃ msg, expandStatic codes path (placeCalls bound.2) = .error msg ∧ Total.Diagnostic path msg))) := by
  cases e : Frame.Logical.CodeScope.read path raw codes.codes header.codeNames with
  | error msg => exact .inl ⟨msg,rfl,CodeScope.error e⟩
  | ok bound =>
    have marker : EndMarker (placeCalls bound.2) := by
      unfold EndMarker
      rw [Calls.terminal,(CodeScope.sites e).2]
      exact h.marker
    refine .inr ⟨bound,rfl,?_⟩
    rcases Static.results (codes := codes) (path := path) marker with ⟨ts,exp⟩ | err
    · refine .inl ⟨ts,exp,?_⟩
      cases g : Frame.Logical.InputGroup.bind path header (Frame.selectPaths ts) with
      | error msg =>
        have bad := InputGroup.applied path header (Frame.selectPaths ts)
        rw [g] at bad
        exact .inr ⟨msg,rfl,bad⟩
      | ok selected =>
        refine .inl ⟨selected,rfl,?_⟩
        cases r : Frame.Logical.CodeScope.resolve path bound.1 selected with
        | ok body => exact .inl ⟨body,rfl⟩
        | error msg => exact .inr ⟨msg,rfl,CodeScope.rejected r⟩
    · exact .inr err

theorem normalized : Frame.Logical.normalizeBody path ts = .ok out ↔
    ∃ folded, ColumnTest.Walk path ts 0 0 #[] folded ∧ Frame.Logical.Updates.expand path folded = .ok out := by
  simp only [Frame.Logical.normalizeBody,bind_result,ColumnTest.expansion]

def WrittenBody (path : String) (input : Array Token) (codes : Frame.Family.Scope) (result : Array Token) :=
  ∃ tokens, Braced path input codes.codes tokens ∧ Frame.Logical.normalizeBody path tokens = .ok result

private def observed (codes : Frame.Family.Scope) (path : String) (raw : Array Token) :=
  match Frame.Logical.Static.expandWithQueries codes path raw with
  | .error _ => {}
  | .ok w => w.queries

private theorem blocks (codes path raw) :
    Frame.Logical.Static.expandWithQueries codes path raw = (do
      let ts ← expandStatic codes path raw
      return ⟨ts,observed codes path raw⟩) := by
  unfold expandStatic Frame.Logical.Static.expand observed
  cases Frame.Logical.Static.expandWithQueries codes path raw <;> rfl

private theorem written (codes path raw) :
    Frame.Logical.Static.prepare codes path raw = (do
      let ts ← expandStatic codes path raw
      Frame.Logical.Static.Elements.expand codes path ⟨ts,observed codes path raw⟩) := by
  rw [Static.Elements.prepare_eq,blocks]
  simp only [bind_assoc,pure_bind]

def Prepared (path : String) (codes : Frame.Family.Scope) (names : List Frame.CodeSelection)
    (raw : Array Token) (result : ScopedBody) (inputs : Header) :=
  ∃ bound placed expanded elements rules grouped resolved tokens, Frame.Logical.CodeScope.read path raw codes.codes names = .ok bound ∧
    Calls.Expansion bound.2 0 (placed : Array Token).toList ∧
    Static.Expansion codes path placed expanded ∧
    Frame.Logical.Static.Elements.expand codes path ⟨expanded,observed codes path placed⟩ = .ok elements ∧
    ResultRules.Expansion elements.tokens false rules ∧
    Frame.Logical.InputGroup.bind path inputs (Frame.selectPaths rules) = .ok grouped ∧
    Frame.Logical.CodeScope.resolve path bound.1 grouped = .ok resolved ∧
    WrittenBody path (markedInputs resolved) codes tokens ∧
    (⟨tokens,⟨Frame.Logical.CodeScope.symbols bound.1 tokens,
       Frame.Logical.CodeScope.queries codes.codes bound.1 resolved elements.queries⟩⟩ : ScopedBody) = result

theorem prepare_iff : prepareBody path raw codes names inputs = .ok result ↔ Prepared path codes names raw result inputs := by
  simp only [prepareBody,written,bind_assoc,pure_bind,bind_result,read_iff,Prepared,WrittenBody,←Calls.place_iff,←Static.expand_iff,ResultRules.expansion]
  simp [pure,Except.pure,and_assoc,exists_and_left]
  constructor
  · rintro ⟨a,b,r,c,hc,u,hu,j,hj,g,hg,d,hd,e,he,f,hf,end_⟩
    exact ⟨a,b,r,c,hc,u,hu,j,hj,g,hg,d,hd,f,⟨e,he,hf⟩,end_⟩
  · rintro ⟨a,b,r,c,hc,u,hu,j,hj,g,hg,d,hd,f,⟨e,he,hf⟩,end_⟩
    exact ⟨a,b,r,c,hc,u,hu,j,hj,g,hg,d,hd,e,he,f,hf,end_⟩

namespace Arguments
open Frame.Logical.Arguments Static

/-- Every inserted marker carries the next operand's site. -/
private theorem written (h : Traced source out.toList) (hit : t ∈ source) :
    Traced source (write t marks out).toList ∧ (write t marks out).back? = some t := by
  have keep : Origin source t := ⟨_, hit, .refl⟩
  have mark (w) : Origin source (t.toSite.token w) := ⟨_,hit,rfl,rfl,Nat.le_refl _,.inr rfl⟩
  induction marks generalizing out with
  | nil =>
    simp only [write,Array.push_toList,Array.back?_push]
    exact ⟨h.append (by simpa [Traced] using keep), trivial⟩
  | cons word more ih =>
    rw [write]
    apply ih
    rw [Array.push_toList]
    exact h.append (by simpa [Traced] using mark word)

private theorem traced (st : Traced source out.toList) (input : rest ⊆ source) :
    Traced source (expand ts rest i out s outer).toList ∧
      (expand ts rest i out s outer).back? = (rest.getLast? <|> out.back?) := by
  induction rest generalizing out i s outer with
  | nil => exact ⟨st, rfl⟩
  | cons t rest ih =>
    let next := enter ts i s outer
    obtain ⟨more,last⟩ := written (marks := next.2.2) st (input (List.mem_cons_self ..))
    obtain ⟨all,end_⟩ := ih (i := i+1) (s := next.1) (outer := next.2.1) more (fun _ m => input (List.mem_cons_of_mem _ m))
    refine ⟨all,?_⟩
    rw [expand,end_,last]
    cases rest <;> simp [List.getLast?_cons]

theorem marked (ts : Array Token) :
    Traced ts.toList (markedInputs ts).toList ∧ (markedInputs ts).back? = ts.back? := by
  unfold markedInputs
  split
  · simpa [Array.emptyWithCapacity_eq] using traced (ts := ts) (i := 0)
      (s := {}) (outer := []) (out := Array.emptyWithCapacity ts.size)
      (by simp [Array.emptyWithCapacity_eq,Traced]) (List.Subset.refl ts.toList)
  · exact ⟨Traced.refl, rfl⟩

end Arguments


private theorem selector_site (mem : u ∈ Frame.selectorParts t) : Static.Located t u := by
  unfold Frame.selectorParts at mem
  split at mem
  · obtain ⟨i,inside,rfl⟩ := List.mem_mapIdx.mp mem
    exact ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩
  · split at mem
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact .refl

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
        simp only [Array.pop_push,Array.push_toList,List.toList_toArray,List.mem_append,List.mem_singleton] at hit
        rcases hit with h | rfl
        · obtain ⟨s,mem,part⟩ := List.mem_flatMap.mp h
          exact ⟨s,by simp [mem],selector_site part⟩
        · exact ⟨_,by simp,.refl⟩
      · simp
  · exact ⟨.refl,rfl⟩

/-- Every token reaching offside layout has an authored site in the
    physical or inline input, including copies and inserted delimiters. -/
theorem Prepared.sites (h : Prepared path codes names raw result inputs) :
    ∃ expanded, Static.Traced raw.toList expanded.toList ∧ expanded.back? = raw.back? ∧
      WrittenBody path expanded codes result.tokens := by
  obtain ⟨body,placed,_,_,ts,_,words,_,scope,calls,sel,elts,rules,group,resolve,braced,rfl⟩ := h
  rw [←Calls.place_iff.mpr calls] at sel
  obtain ⟨origins,marker⟩ := CodeScope.sites scope
  obtain ⟨made,stop⟩ := Static.Elements.sites elts
  obtain ⟨ordered,lastRule⟩ := rules.sites
  obtain ⟨selected,suffix⟩ := selection_sites ts
  obtain ⟨members,ending⟩ := InputGroup.sites group
  obtain ⟨matched,before⟩ := CodeScope.resolved resolve
  obtain ⟨sites,last⟩ := Arguments.marked words
  exact ⟨_,((((origins.trans (Calls.locations body.2)).trans ((sel.all.trans made).trans ordered)).trans (selected.trans members)).trans matched).trans sites,
    ((last.trans before).trans (ending.trans (suffix.trans (lastRule.trans stop)))).trans (sel.terminal.trans ((Calls.terminal body.2).trans marker)),braced⟩

theorem expression_iff (h : Header) : h.expressionBody path codes = .ok result ↔
    Prepared path codes h.codeNames (inlineBody h).toArray result h := by
  let site := h.expression[0]!.toSite
  let ts := if h.expression[0]!.text == "if" || h.outputs.isEmpty then h.expression else #[site.token "return"] ++ h.expression
  have same : (ts.push (site.token "<eof>")).toList = inlineBody h := by
    unfold ts inlineBody site
    dsimp only
    split <;> simp_all
  change prepareBody path (ts.push (site.token "<eof>")) codes h.codeNames h = .ok result ↔ _
  rw [←same,prepare_iff]

/-- The selected authored tokens yield exactly this located,
    braced sequence after preprocessing and offside expansion. -/
def Body (h : Header) (path source : String) (firstLine : Nat) (codes : Frame.Family.Scope)
    (sites : Array Frame.RowOrigin) (tokens : ScopedBody) :=
  ∃ raw, Input h path source firstLine sites raw ∧ Prepared path (if h.expression.isEmpty then Frame.Logical.bodyTables codes sites else codes) h.codeNames raw tokens h

theorem inline_iff (h : Header) (ne : h.expression.isEmpty ≠ true) :
    h.body path source firstLine codes sites = .ok out ↔ Grammar.Lexer.Silent true source.toList ∧
      Prepared path codes h.codeNames (inlineBody h).toArray out h := by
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
      h.body path source firstLine codes sites = failAt path x.toSite "S_SYNTAX" "unexpected indented text after an inline body" := by
  have loc := scan.locations
  have found := (loc.tokens.2 x (by simp)).2
  have read : lexFrame path source firstLine = .ok (x::y::rest).toArray := Grammar.Lexer.lexMixed_ok_iff.mpr scan
  refine ⟨found,?_⟩
  rw [Frame.Logical.Header.body,read]
  simp [bind,Except.bind,inline_]

theorem malformed_body {source : String} (h : Header)
    (scan : Grammar.Lexer.Scan true path (.atPosition firstLine 1) source.toList (.error msg)) :
    h.body path source firstLine codes sites = .error msg := by
  have read : lexFrame path source firstLine = .error msg := Grammar.Lexer.lexMixed_error_iff.mpr scan
  rw [Frame.Logical.Header.body,read]
  rfl

theorem body_iff (h : Header) : h.body path source firstLine codes sites = .ok result ↔
    Body h path source firstLine codes sites result := by
  unfold Body
  by_cases empty : h.expression.isEmpty = true
  · simp only [Frame.Logical.Header.body,if_pos empty,bind_result,lexFrame,Grammar.Lexer.lexMixed_ok_iff,prepare_iff]
    constructor
    · rintro ⟨ts,read,raw,marked,prepared⟩
      exact ⟨_,.physical empty ts read ((Terminal.indent_iff ..).mp marked),prepared⟩
    · rintro ⟨ts,read,prepared⟩
      cases read with
      | physical _ raw read marked =>
        exact ⟨raw,read,_,(Terminal.indent_iff ..).mpr marked,prepared⟩
      | inline ne => contradiction
  · rw [inline_iff h empty,if_neg empty]
    constructor
    · rintro ⟨trivia,done⟩; exact ⟨_,.inline empty trivia,done⟩
    · rintro ⟨ts,read,prepared⟩
      cases read with
      | physical e _ _ _ => contradiction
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
    Frame.Logical.lower path file h source firstLine shapes calls places defaults arithmetic tables scopeName codes sites = .ok ds ↔
      let codes := Frame.Logical.CodeScope.forHeader codes calls.nominals h
      ∃ exits tokens, h.exits arithmetic scopeName = .ok exits ∧ Body h path source firstLine (h.collections codes shapes calls.nominals) sites tokens ∧
        Frame.lower path file h.declaration tokens.tokens (some exits) (members := tokens.members) shapes calls (groups h places) defaults tables codes = .ok ds := by
  simp only [Frame.Logical.lower,bind_result,body_iff,groups]
  constructor
  · rintro ⟨x,a,t,b,c⟩; exact ⟨x,t,a,b,c⟩
  · rintro ⟨x,t,a,b,c⟩; exact ⟨x,a,t,b,c⟩

end ViveProofs.Parser.Layout
