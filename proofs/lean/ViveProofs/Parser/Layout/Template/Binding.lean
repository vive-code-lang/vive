-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Template.Indent
import ViveProofs.Parser.Layout.Template.Reader
import ViveProofs.Diagnostics.Substitution.Columns
import ViveProofs.Text.Cursor

/-! Each bound static row is a copy of the token template under its
    own parameter environment. Interpolations use the existing
    lexical segment semantics of declaration substitution. A token
    inherits the first site of its complete pre-substitution spelling,
    translated by the enclosing indentation. -/
namespace ViveProofs.Parser.Layout.Template
open Vive.Surface
open Vive.Surface.Frame (rowTemplate bindName)
open Diagnostics.Substitution (parts Segment)

private theorem piece_end (ts : Array Token) (i : Nat) (a b : String) (f g : String → String) :
    (Frame.Template.piece ts i a f).1 = (Frame.Template.piece ts i b g).1 := by
  unfold Frame.Template.piece
  split <;> rfl

private theorem gather_end (ts : Array Token) (i : Nat) (a b : String) (f g : String → String) :
    (Frame.Template.gather ts i a f).1 = (Frame.Template.gather ts i b g).1 := by
  conv => lhs; rw [Frame.Template.gather]
  conv => rhs; rw [Frame.Template.gather]
  split
  · dsimp only
    rw [piece_end ts i a b f g]
    split
    · exact gather_end ts _ _ _ f g
    · exact piece_end ts i a b f g
  · rfl
termination_by ts.size-i
decreasing_by have := Frame.Template.piece_progress (ts:=ts) (i:=i) (out:=b) (word:=g); omega

/-- Substituting pieces of a keyword preserves the boundary of the
    whole unjoined template word. -/
theorem keyword_end (env : Frame.Substitution.Bindings) (locals : Option Frame.LocalRow)
    (ts : Array Token) (i : Nat) :
    (Frame.Substitution.keyword env locals ts i).1 = (Frame.Template.entry ts i).1 := by
  unfold Frame.Substitution.keyword Frame.Template.entry
  dsimp only
  split
  · exact gather_end ts i "" "" _ id
  · rfl

/-- An earlier composed keyword cannot provide the header context
    for names inside an input list. -/
theorem inputs_reset (q : Frame.Substitution.Qualifier) (word : Unit → String) :
    q.after '(' word = .bare := by
  cases q <;> rfl

abbrev environment := Frame.Substitution.environment

def substitution (env : Std.HashMap String String) (name : String) :=
  if !name.contains '{' then env.getD name name
  else if Frame.privateName name then
    let base := name.takeWhile (· != '{')
    base ++ String.mk ((parts env (name.drop base.length).toList).flatMap Segment.output)
  else String.mk ((parts env name.toList).flatMap Segment.output)

theorem bind_name (bindings : Std.HashMap String String) (name : String) :
    bindName bindings name = substitution bindings name := by
  unfold bindName substitution
  split
  · rfl
  · split <;> simp only [Diagnostics.Substitution.text_eq,Diagnostics.Substitution.rendered]

/-- Follow the live scope and the selected keyword at this position. -/
def point (ts : Array Token) (outer : Frame.Substitution.Bindings)
    (stack : List Frame.RowBinding.Scope) (i : Nat) (t : Token) (sources : Frame.RowBinding.Lexical) :=
  let live := if stack.isEmpty then [] else Frame.RowBinding.active ts i t stack
  let env := Frame.RowBinding.bindings ts outer live i t sources.rows
  let view := sources.columns env t
  let plain := Frame.RowBinding.unbound view t || Frame.RowBinding.Lexical.literal sources view ts i t
  let value := if plain then t else Frame.RowBinding.token view t sources
  (env,Frame.RowBinding.descend ts env live i value.text sources)

/-- A continuation in an indented body or an open inline selector
    reads the shadowed binding even at a shallower physical column. -/
theorem held_body (ts : Array Token) (s : Frame.RowBinding.Scope) (t : Token)
    (held : s.end?.isSome ∨ s.depth ≠ 0) (opened : s.body ≤ i) (pending : s.end? ≠ some i) :
    (point ts env (s::outer) i t sources).1 =
      if s.worker?.any (fun worker => worker.types.contains i || Frame.RowBinding.interpolated sources.rows t)
        then s.outer else s.inner := by
  cases stop : s.end? with
  | some last =>
    have later : last ≠ i := by simpa [stop] using pending
    simp [point,Frame.RowBinding.bindings,Frame.RowBinding.active,stop,later,opened]
  | none =>
    have nested : s.depth ≠ 0 := by simpa [stop] using held
    by_cases same : Frame.Logical.Rows.depthAfter t.text s.depth = s.depth <;>
      simp [point,Frame.RowBinding.bindings,Frame.RowBinding.active,stop,nested,same,opened]

/-- Visit each preceding token in the authored template to reconstruct
    the stack. A selected keyword opens the scope of its binders. -/
def scopes (sources : Frame.RowBinding.Lexical) (env : Frame.Substitution.Bindings) (ts : Array Token) : Nat → List Frame.RowBinding.Scope
  | 0 => []
  | i+1 => if h : i < ts.size then (point ts env (scopes sources env ts i) i ts[i] sources).2 else []

def bindingsAt (sources : Frame.RowBinding.Lexical) (env : Frame.Substitution.Bindings) (ts : Array Token) (i : Nat) :=
  if h : i < ts.size then (point ts env (scopes sources env ts i) i ts[i] sources).1 else env

/-- Shadowed access affects just the token being read. A nested
    directive still inherits all the bindings available at its head. -/
def envAt (sources : Frame.RowBinding.Lexical) (env : Frame.Substitution.Bindings) (ts : Array Token) (i : Nat) :=
  if h : i < ts.size then sources.columns (bindingsAt sources env ts i) ts[i] else env

def copy (sources : Frame.RowBinding.Lexical) (env : Std.HashMap String String) (ts : Array Token) (i : Nat) (t : Token) :=
  let bound := envAt sources env ts i
  match t.role with
  | .composed parts =>
    let key := (Frame.RowBinding.requestedKey? sources bound t).getD t.text
    match sources.binding? bound t 0 t.text key with
    | some text =>
      if key != t.text && key == text then t else
      let masked := key == t.text && (Frame.RowBinding.explicitKey? bound t).any (fun k => bound[k]? == some k)
      {t with text := if masked then "{" ++ text ++ "}" else text,role := .ordinary}
    | none => Frame.RowBinding.composed bound t parts sources
  | .privateWord .. => match bound[Frame.RowBinding.firstKey bound t sources]? with
      | some text => {t with text,role := .ordinary}
      | none => t
  | _ => {t with text := substitution bound t.text}

def locatedCopy (sources : Frame.RowBinding.Lexical) (sites : Frame.RowSites) (env : Frame.Substitution.Bindings)
    (ts : Array Token) (i : Nat) (t : Token) :=
  if Frame.RowBinding.Lexical.literal sources (envAt sources env ts i) ts i t then t
  else Frame.RowBinding.selected sources sites (envAt sources env ts i) ts i t (copy sources env ts i t)

open Frame.RowBinding in
@[simp] private theorem declaration_literal (lex : Lexical) (h : lex.literal b ts i t) :
    lex.declaration live b ts i t role bound = bound := by
  cases live <;> simp [Lexical.declaration,Id.run,h]

open Frame.RowBinding in
@[simp] private theorem declaration_catalog (lex : Lexical) :
    lex.declaration live b ts i t (.catalog name cell keys) bound = bound := by
  cases live <;> simp [Lexical.declaration,Id.run]

open Frame.RowBinding in
@[simp] private theorem worker_catalog (lex : Lexical) :
    lex.workerColumn live b ts i t (.catalog name cell keys) bound = bound := rfl

/-- A nested cell may select a different place than its declaration spelling. -/
def resolvedCopy (sources : Frame.RowBinding.Lexical) (sites : Frame.RowSites) (env : Frame.Substitution.Bindings)
    (ts : Array Token) (i : Nat) (t : Token) :=
  let stack := scopes sources env ts i
  let live := if stack.isEmpty then [] else Frame.RowBinding.active ts i t stack
  let b := envAt sources env ts i
  let place := locatedCopy sources sites env ts i t
  let bound := if sources.literal b ts i t then t
    else sources.declaration live b ts i t place.role (Frame.RowBinding.resolveCell b ts i place)
  sources.workerColumn live b ts i t place.role bound

/-- A forwarded name is protected according to its supplying invocation. -/
theorem protected_supplier (t : Token) (sources : Array Frame.RowOrigin)
    (site : sources[t.sourceLine-1]? = some row)
    (owner : (row.owner? t.sourceColumn).bind (·.inputs?) = some supplier) :
    Frame.RowBinding.protectedLiteral sources t name = (name.front == '`' && (supplier.find? name).isNone) := by
  cases h : supplier.find? name <;> simp [Frame.RowBinding.protectedLiteral,site,owner,h]

/-- A forwarded declaration keeps the literal name and its supplying site. -/
theorem forwarded_catalog (role : (locatedCopy sources sites env ts i t).role = .catalog place cell keys)
    (lexical : Frame.RowBinding.lexicalOperand (envAt sources env ts i) ts i place) :
    resolvedCopy sources sites env ts i t = locatedCopy sources sites env ts i t := by
  simp only [resolvedCopy,role,worker_catalog]
  split
  · rename_i h
    simp [locatedCopy,h]
  · simp [Frame.RowBinding.resolveCell,Id.run,role,lexical]

/-- An inner expression sees the original place and each subscript's site. -/
theorem forwarded_place (role : (locatedCopy sources sites env ts i t).role = .catalog place cell keys)
    (bound : Frame.RowBinding.Lexical.literal sources (envAt sources env ts i) ts i t = false)
    (whole : Frame.Family.followsQuote (locatedCopy sources sites env ts i t).text = false)
    (operand : Frame.RowBinding.lexicalOperand (envAt sources env ts i) ts i place = false) :
    let got := resolvedCopy sources sites env ts i t
    got.text = place ∧ got.sourceLine = cell.sourceLine ∧ got.sourceColumn = cell.sourceColumn ∧
      got.role = if keys.isEmpty then .ordinary else .indexed keys := by
  simp [resolvedCopy,Frame.RowBinding.resolveCell,Token.atCell,Id.run,bound,role,whole,operand]

/-- Row substitution preserves implicit operand punctuation and its site. -/
theorem delimiter_fixed (delim : t.isDelimiter) :
    locatedCopy sources sites env ts i t = t := by
  simp [locatedCopy,Frame.RowBinding.Lexical.literal,Frame.RowBinding.literal,delim]

/-- An authored bare selector keeps its literal name and lexical site. -/
theorem member_literal (ts : Array Token) (i : Nat) (role : t.role = .ordinary)
    (site : Frame.RowBinding.memberSite #[] (envAt {} env ts i) ts i) (bare : t.text.contains '{' = false)
    (visible : Frame.privateName t.text = false) :
    locatedCopy {} sites env ts i t = t := by
  simp [locatedCopy,Frame.RowBinding.Lexical.literal,Frame.RowBinding.literal,role,site,bare,visible]

private theorem keeps (w : Token) : (Frame.RowBinding.locate sites env key w headers).text = w.text := by
  unfold Frame.RowBinding.locate
  dsimp only
  repeat' first | split | rfl

/-- An exact private key adopts the selected cell, including its own lexical name. -/
theorem bare_catalog (role : t.role = .spelling name) (bare : Frame.RowBinding.protectedLiteral sources.rows t name = false)
    (bound : Frame.RowBinding.Lexical.literal sources (envAt sources env ts i) ts i t = false)
    (supply : substitution (envAt sources env ts i) t.text = value) (changed : t.text ≠ value) :
    let chosen := Frame.RowBinding.locate sites (envAt sources env ts i) t {t with text := value,role := .ordinary}
    locatedCopy sources sites env ts i t = chosen ∧ chosen.text = value := by
  simp [locatedCopy,bound,copy,role,supply,Frame.RowBinding.selected,bare,changed,Id.run,keeps]

/-- The declaration uses the author's site and the place uses the selected cell. -/
theorem protected_declaration (role : t.role = .spelling name) (quoted : Frame.RowBinding.protectedLiteral sources.rows t name)
    (bound : Frame.RowBinding.Lexical.literal sources (envAt sources env ts i) ts i t = false)
    (supply : substitution (envAt sources env ts i) t.text = value) (changed : t.text ≠ value)
    (lexical : Frame.RowBinding.lexicalOperand (envAt sources env ts i) ts i value) :
    let got := locatedCopy sources sites env ts i t
    let chosen := Frame.RowBinding.locate sites (envAt sources env ts i) t {t with text := value, role := .ordinary}
    got.operandName.text = name ∧ got.toSite = t.toSite ∧ got.receiverKey.text = chosen.receiverKey.text ∧
      got.receiverKey.role = .rowPlace (some name) (Frame.RowBinding.placeSite chosen) := by
  simp [locatedCopy,bound,copy,role,supply,Frame.RowBinding.selected,quoted,changed,lexical,
    Token.receiverKey,Token.operandName,Token.privateSpelling?,Id.run]

def Accessible (scope : Frame.RowBinding.Lexical) (env : Frame.Substitution.Bindings) (t : Token) :=
  let key := Frame.RowBinding.cellKey env (Frame.RowBinding.firstKey env t)
  t.text.contains '{' ∨ (if Frame.privateName t.text then scope.before t key else scope.free t key) = false

private theorem supplied (role : t.role = .composed holes)
    (visible : Accessible sources env t)
    (agree : Frame.RowBinding.firstKey env t sources = Frame.RowBinding.firstKey env t) :
    sources.literal env ts i t = false := by
  simp [Frame.RowBinding.Lexical.literal,Frame.RowBinding.literal,Token.isDelimiter,role]
  split <;> rcases visible with here | here <;> simp_all

private theorem usable (scope : Frame.RowBinding.Lexical)
    (visible : Accessible scope env t) (first : Frame.RowBinding.firstKey env t = label)
    (key : env[label]? = some value) : scope.excludes t 0 t.text label = false := by
  have found : env.contains label := by simp [Std.HashMap.contains_eq_isSome_getElem?,key]
  unfold Accessible at visible
  simp only [first,Frame.RowBinding.cellKey,found,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte] at visible
  rcases visible with hole | value
  · simp [Frame.RowBinding.Lexical.excludes,hole]
  · by_cases hidden : Frame.privateName t.text <;> simp_all [Frame.RowBinding.Lexical.excludes]

private theorem whole_key (role : t.role = .composed holes)
    (plain : Frame.RowBinding.explicitKey? env t = none)
    (read : Frame.RowBinding.Lexical.binding? scope env t 0 t.text t.text = some value) :
    Frame.RowBinding.firstKey env t scope = t.text := by
  unfold Frame.RowBinding.firstKey
  rw [role]
  split <;> simp_all [Frame.RowBinding.requestedKey?]

private theorem whole_visible (role : t.role = .composed holes)
    (visible : Accessible scope env t)
    (plain : Frame.RowBinding.explicitKey? env t = none) (key : env[t.text]? = some value) :
    scope.excludes t 0 t.text t.text = false ∧
    Frame.RowBinding.firstKey env t scope = t.text ∧
    Frame.RowBinding.firstKey env t = t.text := by
  have first : Frame.RowBinding.firstKey env t = t.text := by
    apply whole_key (value:=value) role plain
    simp [Frame.RowBinding.Lexical.binding?,Frame.RowBinding.Lexical.excludes,key]
  have ok := usable scope visible first key
  refine ⟨ok, ?_, first⟩
  apply whole_key (value:=value) role plain
  simp [Frame.RowBinding.Lexical.binding?,key,ok]

/-- A binding for the whole generated name replaces its remaining private parts. -/
theorem completed_name (role : t.role = .composed holes)
    (visible : Accessible sources (envAt sources env ts i) t)
    (plain : Frame.RowBinding.explicitKey? (envAt sources env ts i) t = none) (key : (envAt sources env ts i)[t.text]? = some value) :
    (locatedCopy sources sites env ts i t).text = value := by
  obtain ⟨ok, whole, first⟩ := whole_visible role visible plain key
  have match_ : sources.literal (envAt sources env ts i) ts i t = false :=
    supplied role visible (whole.trans first.symm)
  simp [locatedCopy,match_,Id.run,Frame.RowBinding.selected,role,copy,Frame.RowBinding.requestedKey?,plain,key,Frame.RowBinding.Lexical.binding?,ok,Option.filter,keeps]

/-- The complete inner key also supplies the source site of its selected cell. -/
theorem completed_site (sites : Frame.RowSites) (role : t.role = .composed holes)
    (visible : Accessible sources (envAt sources env ts i) t)
    (plain : Frame.RowBinding.explicitKey? (envAt sources env ts i) t = none)
    (key : (envAt sources env ts i)[t.text]? = some value) (at_ : sites.get? t.text = some cell)
    (bare : t.text.front ≠ '{') (name : roleMarker t.text = false) :
    let got := locatedCopy sources sites env ts i t
    got.sourceLine = cell.sourceLine ∧ got.sourceColumn = cell.sourceColumn := by
  have found : (envAt sources env ts i).contains t.text := by simp [Std.HashMap.contains_eq_isSome_getElem?,key]
  have filled : sites.isNone = false := by cases sites <;> simp_all [Frame.RowSites.get?]
  obtain ⟨ok, whole, first⟩ := whole_visible role visible plain key
  have match_ : sources.literal (envAt sources env ts i) ts i t = false :=
    supplied role visible (whole.trans first.symm)
  simp [locatedCopy,match_,Frame.RowBinding.selected,role,copy,Frame.RowBinding.requestedKey?,plain,key,Frame.RowBinding.Lexical.binding?,ok,Option.filter,Frame.RowBinding.locate,Frame.RowBinding.cellKey,
    whole,filled,name,bare,at_,Token.atCell,Id.run]

/-- A single private hole takes an explicit binding even if its bare
    spelling is also bound. An identity entry masks the binder itself. -/
theorem explicit_hole (role : t.role = .composed holes)
    (visible : Accessible sources (envAt sources env ts i) t)
    (explicit : Frame.RowBinding.requestedKey? sources (envAt sources env ts i) t = some hole)
    (bind : (envAt sources env ts i)[hole]? = some value) (different : hole ≠ value) :
    (locatedCopy sources sites env ts i t).text = value := by
  have written : Frame.RowBinding.explicitKey? (envAt sources env ts i) t = some hole := by
    unfold Frame.RowBinding.requestedKey? at explicit
    cases key : Frame.RowBinding.explicitKey? (envAt sources env ts i) t <;>
      simp [key,Option.filter] at explicit
    split at explicit <;> simp_all
  obtain ⟨first, whole⟩ : Frame.RowBinding.firstKey (envAt sources env ts i) t = hole ∧
      Frame.RowBinding.firstKey (envAt sources env ts i) t sources = hole := by
    have raw := written
    unfold Frame.RowBinding.explicitKey? Frame.Family.wholeHole? at raw
    split at raw
    · rename_i m eq
      constructor
      · simp [Frame.RowBinding.firstKey,eq,Frame.RowBinding.requestedKey?,written]
      · simp [Frame.RowBinding.firstKey,eq,explicit]
    · simp at raw
  have ok := usable sources visible first bind
  have match_ : sources.literal (envAt sources env ts i) ts i t = false :=
    supplied role visible (whole.trans first.symm)
  simp [locatedCopy,match_,Id.run,Frame.RowBinding.selected,role,copy,
    explicit,written,bind,Frame.RowBinding.Lexical.binding?,ok,Option.filter,different,Ne.symm different,keeps]

/-- Each selected cell has a binder on or after the worker declaration.
    A read without an alias selects only its slot or its written name. -/
theorem worker_column {headers : Frame.RowHeaders} {w : Frame.WorkerRead} {has : String → Bool}
    (hit : Frame.RowBinding.workerColumn? headers has name slot w = some key) :
    ∃ names line, (names,line) ∈ headers ∧ w.line ≤ line ∧ names.contains key ∧ has key ∧
      (key = slot ∨ w.alias? = some key ∨ key = name ∨ w.alias?.isSome ∧ key = "`" ++ name ++ "`") := by
  unfold Frame.RowBinding.workerColumn? at hit
  obtain ⟨⟨names,line⟩,mem,found⟩ := List.exists_of_findSome?_eq_some hit
  refine ⟨names,line,mem,?_⟩
  clear hit mem
  dsimp at found
  cases alias : w.alias? <;> simp only [alias,guard,Option.filter] at found
  all_goals (repeat' split at found) <;> simp_all [failure]

theorem earlier_columns {sources : Frame.RowBinding.Lexical} (role : t.role = .privateWord slot (some w))
    (older : ∀ h ∈ sources.headers, h.2 < w.line) :
    Frame.RowBinding.firstKey env t sources = slot := by
  simp only [Frame.RowBinding.firstKey,role]
  change (Frame.RowBinding.workerColumn? sources.headers env.contains t.text slot w).getD slot = slot
  cases hit : Frame.RowBinding.workerColumn? sources.headers env.contains t.text slot w with
  | none => rfl
  | some key =>
    obtain ⟨names,line,mem,after_,_⟩ := worker_column hit
    have before := older (names,line) mem
    exact False.elim (Nat.not_lt.mpr after_ before)

/-- A local uses its private key. A worker role can also select a nearer column. -/
theorem private_operand (role : t.role = .privateWord slot formal)
    (first : Frame.RowBinding.firstKey (envAt sources env ts i) t sources = key)
    (bound : Frame.RowBinding.Lexical.literal sources (envAt sources env ts i) ts i t = false) :
    (locatedCopy sources sites env ts i t).text = (envAt sources env ts i).getD key t.text := by
  simp only [locatedCopy,role,bound,Bool.false_eq_true,↓reduceIte,keeps,copy,first,Std.HashMap.getD_eq_getD_getElem?]
  cases (envAt sources env ts i)[key]? <;> simp [Id.run,Frame.RowBinding.selected,role,keeps]

/-- A selected operand also resolves to the selected physical place. -/
theorem private_place (role : t.role = .privateWord slot formal)
    (first : Frame.RowBinding.firstKey (envAt sources env ts i) t sources = key) :
    (copy sources env ts i t).placeKey.text = (envAt sources env ts i).getD key slot := by
  simp only [copy,role,first,Std.HashMap.getD_eq_getD_getElem?]
  cases (envAt sources env ts i)[key]? <;> simp [Token.placeKey,role]

/-- A shadowed operand inherits the cell’s spelling, place and origin. -/
theorem private_cell (sites : Frame.RowSites) (role : t.role = .privateWord slot formal)
    (first : Frame.RowBinding.firstKey (envAt sources env ts i) t sources = key)
    (bound : Frame.RowBinding.Lexical.literal sources (envAt sources env ts i) ts i t = false)
    (value : (envAt sources env ts i)[key]? = some name) (at_ : sites.get? key = some cell)
    (bare : key.front ≠ '{') (operand : roleMarker key = false) :
    let got := locatedCopy sources sites env ts i t
    got.text = name ∧ got.placeKey.text = cell.place name ∧
      got.sourceLine = cell.sourceLine ∧ got.sourceColumn = cell.sourceColumn := by
  have filled : sites.isNone = false := by cases sites <;> simp_all [Frame.RowSites.get?]
  cases selected : cell.role <;> cases keys : cell.indices? <;>
    simp [locatedCopy,Frame.RowBinding.selected,bound,copy,role,value,Frame.RowBinding.locate,Frame.RowBinding.cellKey,first,filled,
      bare,operand,at_,Frame.CellSite.place,keys,selected,Token.placeKey,Token.atCell,Id.run]

private theorem copied_name (role : t.role = .ordinary)
    (bound : Frame.RowBinding.Lexical.literal sources (envAt sources env ts i) ts i t = false) :
    (locatedCopy sources sites env ts i t).text = substitution (envAt sources env ts i) t.text := by
  simp [locatedCopy,Id.run,Frame.RowBinding.selected,role,bound,keeps,copy]

/-- An interpolation asks for the cell explicitly in every position. -/
theorem explicit_name (role : t.role = .ordinary) (hole : t.text.contains '{') :
    (locatedCopy sources sites env ts i t).text = substitution (envAt sources env ts i) t.text :=
  copied_name role (by simp [Frame.RowBinding.Lexical.literal,Frame.RowBinding.literal,Token.isDelimiter,role,hole])

/-- The name after a procedure keyword binds even before a shared signature. -/
theorem procedure_name (ts : Array Token) (i : Nat) (first : i > 0) (role : t.role = .ordinary)
    (visible : Frame.RowBinding.Lexical.free sources t t.text = false) (keyword : ts[i-1]!.text = "fn" ∨ ts[i-1]!.text = "proc") :
    (locatedCopy sources sites env ts i t).text = substitution (envAt sources env ts i) t.text := by
  apply copied_name role
  rcases keyword with fn | proc <;>
    simp_all [Frame.RowBinding.Lexical.literal,Frame.RowBinding.literal,Token.isDelimiter,Frame.RowBinding.memberSite,Frame.Substitution.procedureHead]

/-- An anonymous header's signature binds even before a result type. -/
theorem closure_signature (ts : Array Token) (i : Nat) (first : i > 0) (role : t.role = .ordinary)
    (visible : Frame.RowBinding.Lexical.free sources t t.text = false) (colon : ts[i-1]!.text = ":") :
    (locatedCopy sources sites env ts i t).text = substitution (envAt sources env ts i) t.text := by
  apply copied_name role
  simp_all [Frame.RowBinding.Lexical.literal,Frame.RowBinding.literal,Token.isDelimiter,Frame.RowBinding.memberSite]

private theorem bare_front (s : String) (no : s.contains '{' = false) : s.front ≠ '{' := by
  rcases s with ⟨_ | ⟨c,cs⟩⟩
  · decide
  have char : (String.mk (c::cs)).front = c := (ViveProofs.Text.Suffix.start _).char
  rw [char]
  intro eq
  have yes := (ViveProofs.Text.contains_iff (String.mk (c::cs)) '{').mpr (by simp [eq])
  simp [yes] at no

private theorem unbound_role (h : Frame.RowBinding.unbound env t = true) :
    t.role = .ordinary ∨ ∃ k, t.role = .spelling k := by
  simp only [Frame.RowBinding.unbound,Bool.and_eq_true] at h
  have test := h.1.1.1
  split at test <;> simp_all

open Frame.RowBinding in
theorem unbound_copy (sites : Frame.RowSites) (plain : unbound env t = true) :
    token env t scope = t ∧ locate sites env t t scope = t := by
  have roles := unbound_role plain
  simp only [unbound,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true'] at plain
  obtain ⟨⟨⟨_,range⟩,no⟩,miss⟩ := plain
  have none := Std.HashMap.getElem?_eq_none_of_contains_eq_false miss
  have front := bare_front t.text no
  rcases roles with role | ⟨_,role⟩ <;>
    simp only [token,bound?,Option.getD_none,role,bindName,no,Bool.not_false,↓reduceIte,Std.HashMap.getD_eq_getD_getElem?,none] <;>
    cases site : sites.get? t.text <;> simp [locate,cellKey,firstKey,role,range,front,none,site,Id.run]

theorem bindings_eq (h : i < (ts : Array Token).size) :
    let stack := scopes sources env ts i
    let live := if stack.isEmpty then [] else Frame.RowBinding.active ts i ts[i] stack
    Frame.RowBinding.bindings ts env live i ts[i] sources.rows = bindingsAt sources env ts i := by
  simp only [bindingsAt,dif_pos h,point]

theorem descend_eq (h : i < (ts : Array Token).size) :
    let stack := scopes sources env ts i
    let live := if stack.isEmpty then [] else Frame.RowBinding.active ts i ts[i] stack
    let outer := bindingsAt sources env ts i
    let b := sources.columns outer ts[i]
    let plain := Frame.RowBinding.unbound b ts[i] || Frame.RowBinding.Lexical.literal sources b ts i ts[i]
    let value := if plain then ts[i] else Frame.RowBinding.token b ts[i] sources
    Frame.RowBinding.descend ts outer live i value.text sources = scopes sources env ts (i+1) := by
  simp only [bindingsAt,scopes,dif_pos h,point]

theorem emitted_eq (live : i < (ts : Array Token).size) :
    let b := sources.columns (bindingsAt sources env ts i) ts[i]
    let plain := Frame.RowBinding.unbound b ts[i] || Frame.RowBinding.Lexical.literal sources b ts i ts[i]
    let value := if plain then ts[i] else Frame.RowBinding.token b ts[i] sources
    let stack := scopes sources env ts i
    let active := if stack.isEmpty then [] else Frame.RowBinding.active ts i ts[i] stack
    let place := if plain then ts[i] else Frame.RowBinding.selected sources sites b ts i ts[i] value
    let result := sources.declaration active b ts i ts[i] place.role
      (if plain then ts[i] else Frame.RowBinding.resolveCell b ts i place)
    sources.workerColumn active b ts i ts[i] place.role result = resolvedCopy sources sites env ts i ts[i] := by
  dsimp only
  rw [show sources.columns (bindingsAt sources env ts i) ts[i] = envAt sources env ts i by
    simp [envAt,live]]
  have here : Frame.RowBinding.token (envAt sources env ts i) ts[i] sources = copy sources env ts i ts[i] := by
    have same (v : Token) (text : String) :
        (if text == v.text then none else some {v with text}).getD v = {v with text} := by
      split <;> simp_all
    simp only [Frame.RowBinding.token,Frame.RowBinding.bound?,copy,bind_name,same]
    split
    · simp_all <;> rfl
    · split
      · rename_i _ _ role
        simp only [role]
        cases (envAt sources env ts i)[Frame.RowBinding.firstKey (envAt sources env ts i) ts[i] sources]? <;> rfl
      · simp_all
  rw [here]
  by_cases skip : Frame.RowBinding.unbound (envAt sources env ts i) ts[i]
  · obtain ⟨plain,same⟩ := unbound_copy (scope:=sources) sites skip
    rw [here] at plain
    rcases unbound_role skip with role | ⟨_,role⟩ <;>
      by_cases literal : Frame.RowBinding.Lexical.literal sources (envAt sources env ts i) ts i ts[i] <;>
      simp [resolvedCopy,locatedCopy,literal,skip,Id.run,Frame.RowBinding.selected,plain,same,
        Frame.RowBinding.resolveCell,role]
  · by_cases literal : Frame.RowBinding.Lexical.literal sources (envAt sources env ts i) ts i ts[i] <;>
      simp [resolvedCopy,locatedCopy,literal,skip]

open Frame.RowBinding in
theorem plain_view (scope : Lexical) (env : Frame.Substitution.Bindings) (t : Token) :
    (if unbound env t then env else scope.columns env t) = scope.columns env t ∧
    unbound env t = unbound (scope.columns env t) t := by
  by_cases simple : t.role = .ordinary ∨ ∃ k, t.role = .spelling k
  · by_cases hole : t.text.contains '{'
    · simp [unbound,hole]
    have head := bare_front t.text (Bool.eq_false_iff.mpr hole)
    rcases simple with role | ⟨_,role⟩ <;>
      simp [Lexical.columns,Frame.Family.bracedName,Frame.Family.inBraces,head,role,hole]
  · have bound (e) : unbound e t = false := Bool.eq_false_iff.mpr fun h => simple (unbound_role h)
    simp [bound]

theorem walk_eq (sources : Frame.RowBinding.Lexical) (sites : Frame.RowSites) (env : Frame.Substitution.Bindings) (ts : Array Token) (i : Nat) (out : Array Token)
    (saved : Frame.RowBinding.InnerRows) :
    (Frame.RowBinding.walk ts env i (scopes sources env ts i) out sites sources saved).1.toList =
      out.toList ++ (ts.toList.mapIdx (resolvedCopy sources sites env ts)).drop i := by
  rw [Frame.RowBinding.walk]
  split
  · rename_i live
    dsimp only
    have view := plain_view sources (bindingsAt sources env ts i) ts[i]
    rw [bindings_eq live,view.1,view.2,descend_eq live]
    rw [emitted_eq live,walk_eq,List.drop_eq_getElem_cons (show i < (ts.toList.mapIdx (resolvedCopy sources sites env ts)).length by simpa)]
    simp
  · rename_i end_
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt end_),List.append_nil]
termination_by ts.size-i

def aligned (ts : Array Token) (removed : Nat) :=
  (ts.toList.mapIdx (positioned ts removed)).toArray

private theorem aligned_eq (ts : Array Token) (removed : Nat) :
    Frame.RowBinding.dedent ts removed = aligned ts removed := by
  apply Array.toList_inj.mp
  simpa [aligned] using dedent_eq ts removed

def addressed (env : Frame.Substitution.Bindings) (lex : Frame.RowBinding.Lexical) (t : Token) :=
  if lex.supplied.isEmpty then t else lex.selectedInput env t

abbrev renamed (env : Frame.Substitution.Bindings) (ts : Array Token) (lex : Frame.RowBinding.Lexical) :=
  let index := Frame.RowBinding.pendingNames lex env ts
  fun i t => addressed env lex (if index.words.isEmpty then t else Frame.RowBinding.rename lex index env ts i t)

theorem prepared_eq (env ts lex) :
    Frame.RowBinding.prepared env ts lex = ts.mapIdx (renamed env ts lex) := by
  unfold Frame.RowBinding.prepared renamed addressed
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    apply Array.ext <;> simp [h.1,h.2]
  · rfl

@[simp] theorem prepared_size (env ts lex) : (Frame.RowBinding.prepared env ts lex).size = ts.size := by
  rw [prepared_eq,Array.size_mapIdx]

def Substituted (env : Frame.Substitution.Bindings) (removed : Nat) (ts out : Array Token) (sites : Frame.RowSites := none)
    (sources : Frame.RowBinding.Lexical := {}) :=
  ∃ template, Rejoin ts 0 template ∧
    let body := Frame.RowBinding.prepared env (aligned template.toArray removed) sources
    out.toList = body.toList.mapIdx (resolvedCopy sources sites env body)

abbrev Instantiated (names values : Array String) (removed : Nat) (ts out : Array Token)
    (sites : Frame.RowSites := none) (sources : Frame.RowBinding.Lexical := {}) :=
  let picked := sources.assigned (environment names values) sites
  Substituted picked.1 removed ts out picked.2 {sources with cells := picked.2}

theorem apply_iff {f : Frame.Family} {row : Array String × Nat} :
    (Frame.RowBinding.apply parent f row (Frame.RowBinding.dedent (rowTemplate ts) removed) sources).1 = out ↔
      Substituted (Frame.RowBinding.Lexical.boundColumns sources parent f row).1 removed ts out
        (Frame.RowBinding.Lexical.boundColumns sources parent f row).2 {sources with cells := (Frame.RowBinding.Lexical.boundColumns sources parent f row).2} := by
  rw [aligned_eq]
  let body := aligned (rowTemplate ts) removed
  let sel := Frame.RowBinding.Lexical.boundColumns sources parent f row
  let scope := {sources with cells := sel.2}
  let issued := Frame.RowBinding.prepared sel.1 body scope
  have eq : (Frame.RowBinding.apply parent f row body sources).1.toList =
      issued.toList.mapIdx (resolvedCopy scope sel.2 sel.1 issued) := by
    simpa [Frame.RowBinding.apply,Frame.RowBinding.Lexical.boundColumns,scopes,scope,sel,issued] using
      walk_eq scope sel.2 sel.1 issued 0 (Array.mkEmpty issued.size) #[]
  constructor
  · rintro rfl
    exact ⟨_,source ts,by simpa using eq⟩
  · rintro ⟨template,model,spelled⟩
    rw [model.unique (source ts),Array.toArray_toList] at spelled
    exact Array.toList_inj.mp (eq.trans spelled.symm)

private theorem fields (names values : Array String) (k : String) :
    ((Frame.Substitution.environment names values).contains k || names.contains k) = names.contains k := by
  simp [←Std.HashMap.mem_iff_contains,Frame.Substitution.environment,Frame.Substitution.columns]
  intro _ h _
  exact Array.mem_toList_iff.mp (List.of_mem_zip h).1

theorem row_iff {f : Frame.Family} {row : Array String × Nat} :
    (Frame.RowBinding.apply none f row (Frame.RowBinding.dedent (rowTemplate ts) removed) sources).1 = out ↔
      Instantiated f.names row.1 removed ts out (f.origins row.2) sources := by
  rw [apply_iff]
  simp only [Instantiated,Frame.RowBinding.Lexical.boundColumns,Frame.RowBinding.columns,Frame.Family.origins,fields,Std.HashMap.contains_empty,Bool.false_or]

theorem Substituted.origin (h : Substituted env removed ts out sites sources) (hit : t ∈ out.toList) :
    ∃ i j k, i < j ∧ j ≤ ts.size ∧ k < (rowTemplate ts).size ∧
      (∀ a, i ≤ a → a < j → ts[a]!.line = ts[i]!.line ∧ ts[a]!.column = ts[i]!.column + extent ts i a) ∧
      let body := aligned (rowTemplate ts) removed
      t = resolvedCopy sources sites env (Frame.RowBinding.prepared env body sources) k
        (renamed env body sources k (positioned (rowTemplate ts) removed k (spanToken ts i j))) := by
  obtain ⟨template,trace,eq⟩ := h
  have arrived := trace.unique (source ts)
  subst template
  dsimp only at eq
  rw [eq,Array.toArray_toList] at hit
  obtain ⟨k,inside,rfl⟩ := List.mem_mapIdx.mp hit
  have raw : k < (rowTemplate ts).toList.length := by simpa [aligned] using inside
  obtain ⟨i,j,_,e⟩ := trace.member (List.getElem_mem raw)
  refine ⟨i,j,k,e.bounds.1,e.bounds.2,by simpa using raw,fun _ => e.position,?_⟩
  simp only [prepared_eq,Array.toList_mapIdx,aligned,List.toList_toArray,List.getElem_mapIdx]
  rw [e.origin]

theorem Substituted.size (h : Substituted env removed ts out sites sources) : out.size = (rowTemplate ts).size := by
  obtain ⟨template,trace,copy_⟩ := h
  rw [trace.unique (source ts)] at copy_
  simpa [aligned] using congrArg List.length copy_

theorem Substituted.bound (h : Substituted env removed ts out sites sources) : out.size ≤ ts.size := by
  rw [h.size]
  exact Frame.rowTemplate_size ts

end ViveProofs.Parser.Layout.Template
