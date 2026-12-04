-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Recursive
import Vive.C.Service.Body.Parser.Selection
import Vive.C.Views.Search.Parser
import Vive.C.Service.Body.Parser.Cleanup
import Vive.C.Service.Body.Parser.Forwarding
import Vive.C.Service.Body.Parser.Fork

/-! Read a complete function in the closed service's C profile. The
outer declaration, labels, scalar fragments and owner accessors use
the existing C grammars. A private-bank adapter supplies the additional
rows for one activation. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Variable Vars)
open Scalar (Tokens Token)
open Scalar.Parser (Declarations)

/-- Each parsed block ends with a transfer. An unlabelled block after
    that transfer has no incoming edge, but its syntax is still consumed. -/
private def labels (read : Parse Block) : Nat → Tokens → Option (List (String × Block))
  | _,[.symbol "}"] => some []
  | fuel+1,.name name :: .symbol ":" :: rest => do
    guard (Scalar.Lexer.identifier name)
    let (op,rest) ← read rest
    return (name,op) :: (← labels read fuel rest)
  | fuel+1,ts => do
    let (_,rest) ← read ts
    labels read fuel rest
  | 0,_ => none

private def prologue (vars : Vars) : Parse (Option (Storage.Term × Call))
  | .name "if" :: .symbol "(" :: ts => do
    let (test,.symbol ")" :: .name "return" :: ts) ← Storage.Parser.expression ts | none
    let (site,.symbol ";" :: tail) ← callHead vars ts | none
    return (some (test,{site with tail := true}),tail)
  | ts => some (none,ts)

/-- A range-specialized family dispatches before the initial jump.
    The internal names cannot be C identifiers. -/
private def dispatch (w : Proc) : Option (Storage.Term × Call) → Proc
  | none => w
  | some (test,site) =>
    let choose := Block.mk [] (.structured ⟨[.branch test "%tail"],.label w.entry⟩)
    let exec := Block.mk [] (.invoke site)
    {w with entry := "%dispatch",blocks := ("%dispatch",choose)::("%tail",exec)::w.blocks}

/-- Read ordinary scalar labels with the typed storage grammar when
    requested. Library expressions recognized by the scalar grammar
    retain its intrinsic helper interpretation. -/
private def labelBody (typed : Bool) (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  let result ← block vs ts
  if typed && (result.1.last matches .raw _) then
    if let some (op,rest) := block vs ts true then
      if let .structured body := op.last then
        if !body.calls (fun _ => true) then return (op,rest)
  return result

private def worker (typed : Bool) (helpers : List Trampoline) (tokens : Tokens) : Option Function := do
  let (h,.symbol "{" :: tail) ← header tokens | none
  let (vars,literals,ts) := locals tail.length tail
  let first := (vars.map Variable.slot).foldl max h.params.length + 1
  let vars := vars.map (fun v => if v.name.startsWith "place" then {v with slot := first+v.slot} else v)
  let (pre,ts) := (prologue (h.params++vars) ts).getD (none,ts)
  let scope := {decls with locals := fun _ => (vars,ts)}
  guard (!h.reserved)
  let tokens := .name "static" :: .name "inline" :: (← linkage tokens)
  let read := fun vs ts => forkBlock helpers vs ts <|> labelBody typed vs ts
  let plain := Scalar.Parser.readFunction scope (fun vs ts => (labels (read vs) ts.length ts).map ([],·)) "" (lex := fun _ => some tokens)
  let rich := fun rs => forkBlock helpers (h.params++vars) rs <|> block (h.params++vars) rs true
  let (w,tempCount) ← plain.map (·,0) <|> readControl h.name h.params vars ts rich
  guard ((w.name.startsWith "vv_p_" || w.name.startsWith "p_") && decide (w.vars.map Variable.slot).Nodup)
  guard (w.vars.all (fun v => Types.supports v.ty))
  return {symbol := w.name,proc := dispatch w pre,signed := h.signed,banked := h.banked,literals,tempCount}

def firstFunction (level : Nat) (seen : Tokens) : Tokens → Option (Tokens × Tokens)
  | [] => none
  | tok::rest =>
    if tok == .symbol "}" && level == 1 then some ((tok::seen).reverse,rest) else
    let height := if tok == .symbol "{" then level+1 else if tok == .symbol "}" then level-1 else level
    firstFunction height (tok::seen) rest

private def members (typed : Bool) (catalog : Storage.Catalog) : Nat → Tokens → Option (List Function)
  | 0,_ => none
  | n+1,ts => do
    let (helpers,ts) ← trampolines ts.length ts
    let (fn,rest) ← firstFunction 0 [] ts
    let w := { (← worker typed helpers fn) with catalog }
    if rest.isEmpty then return [w]
    if let some f := forwarding w rest then return [f]
    return w :: (← members typed catalog n rest)

private def familyWith (context : Storage.Catalog) (text : String) (typed : Bool) : Option (List Function) := do
  let ts ← tokens text
  members typed context ts.length ts

def selectedFamily (context : Storage.Catalog) (text : String) := familyWith context text false

/-- A grouped definition may include the specialized worker followed
by its dispatcher, or the private row adapter of a single worker. -/
def family (text : String) (context : Storage.Catalog := {}) (profile : Vive.C.Service.Profile := {}) : Option (List Function) := do
  selectedFamily context (← original profile text)

def parse (text : String) (context : Storage.Catalog := {}) (profile : Vive.C.Service.Profile := {}) : Option Function := do
  let [f] ← family text context profile | none
  return f

def unit (definitions : List String) (context : Storage.Catalog := {}) (profile : Vive.C.Service.Profile := {}) :=
  definitions.flatMap (fun d => (family d context profile).getD [])

private def layouts (texts : List String) (observe : Bool) : Storage.Catalog :=
  texts.foldl (fun seen raw =>
    if let some ts := tokens raw then Cleanup.declarations seen ts else seen)
    {types := Storage.initial observe,observed := observe}

def catalog (declarations : List String) (profile : Vive.C.Service.Profile := {}) : Storage.Catalog :=
  layouts (declarations.filterMap (original profile)) profile.observe

def hasWalker (u : C.TranslationUnit) :=
  u.declarations.any (fun t => (t.splitOn "static void vv_drop_walk(").length > 1)

def catalogOf (u : C.TranslationUnit) (src : Selection) : Storage.Catalog :=
  {layouts src.declarations src.observe with searches := Views.Search.Parser.kernels u.definitions}

def catalogOfUnit (u : C.TranslationUnit) (profile : Vive.C.Service.Profile := {}) := catalogOf u (select u profile)

def compileWith (u : C.TranslationUnit) (src : Selection) (typed : Bool) : Definitions :=
  let context := catalogOf u src
  let workers := src.definitions.flatMap (fun text => (familyWith context text typed).getD [])
  if hasWalker u then
    let extra := src.declarations.flatMap (fun text => (tokens text).elim [] (Recursive.helpers context))
    (workers++extra).map Recursive.link
  else workers

def compile (u : C.TranslationUnit) (src : Selection) := compileWith u src false

def translationAt (u : C.TranslationUnit) (profile : Vive.C.Service.Profile) := compile u (select u profile)

def translation (u : C.TranslationUnit) := translationAt u {}

theorem found (h : find? (unit texts context profile) name = some f) :
    ∃ text ∈ texts, ∃ fs, family text context profile = some fs ∧ f ∈ fs ∧ f.symbol = name := by
  obtain ⟨t,mem,fs⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
  cases eq : family t context profile with
  | none => simp [eq] at fs
  | some xs =>
    simp only [eq,Option.getD_some] at fs
    exact ⟨t,mem,xs,eq,fs,by simpa using List.find?_some h⟩

end Vive.C.Service.Body.Parser
