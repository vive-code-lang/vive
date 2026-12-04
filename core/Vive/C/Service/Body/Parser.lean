-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Recursive
import Vive.C.TranslationUnit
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

private def quoted : List String → Option Tokens
  | [code] => tokenize code
  | code::raw::args => do
    let xs ← tokenize code
    let field := "\"" ++ raw ++ "\""
    guard (raw.toNat?.any (toString · == raw) || (octets field).isSome)
    return xs ++ [.symbol field] ++ (← quoted args)
  | _ => none

def lex (text : String) (profile : Vive.C.Service.Profile := {}) : Option Tokens := do
  let hint := "#if defined(__clang__) && __has_attribute(musttail)\n__attribute__((musttail))\n#endif"
  let src ← Scalar.Lexer.functionSource (text.replace hint "")
  let lines ← profile.preprocess src
  quoted ((String.intercalate "\n" lines).splitOn "\"")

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

private def worker (helpers : List Trampoline) (tokens : Tokens) : Option Function := do
  let (h,.symbol "{" :: tail) ← header tokens | none
  let (vars,literals,ts) := locals tail.length tail
  let first := (vars.map Variable.slot).foldl max h.params.length + 1
  let vars := vars.map (fun v => if v.name.startsWith "place" then {v with slot := first+v.slot} else v)
  let (pre,ts) := (prologue (h.params++vars) ts).getD (none,ts)
  let scope := {decls with locals := fun _ => (vars,ts)}
  guard (!h.reserved)
  let tokens := .name "static" :: .name "inline" :: (← linkage tokens)
  let read := fun vs ts => forkBlock helpers vs ts <|> block vs ts
  let plain := Scalar.Parser.readFunction scope (fun vs ts => (labels (read vs) ts.length ts).map ([],·)) "" (lex := fun _ => some tokens)
  let rich := fun rs => forkBlock helpers (h.params++vars) rs <|> block (h.params++vars) rs true
  let (w,tempCount) ← plain.map (·,0) <|> readControl h.name h.params vars ts rich
  guard (w.name.startsWith "vv_p_" && decide (w.vars.map Variable.slot).Nodup)
  guard (w.vars.all (fun v => Types.supports v.ty))
  return {symbol := w.name,proc := dispatch w pre,signed := h.signed,banked := h.banked,literals,tempCount}

private def first (level : Nat) (seen : Tokens) : Tokens → Option (Tokens × Tokens)
  | [] => none
  | tok::rest =>
    if tok == .symbol "}" && level == 1 then some ((tok::seen).reverse,rest) else
    let height := if tok == .symbol "{" then level+1 else if tok == .symbol "}" then level-1 else level
    first height (tok::seen) rest

private def members (catalog : Storage.Catalog) : Nat → Tokens → Option (List Function)
  | 0,_ => none
  | n+1,ts => do
    let (helpers,ts) ← trampolines ts.length ts
    let (fn,rest) ← first 0 [] ts
    let w := { (← worker helpers fn) with catalog }
    if rest.isEmpty then return [w]
    if let some f := forwarding w rest then return [f]
    return w :: (← members catalog n rest)

/-- A grouped definition may include the specialized worker followed
by its dispatcher, or the private row adapter of a single worker. -/
def family (text : String) (context : Storage.Catalog := {}) (profile : Vive.C.Service.Profile := {}) : Option (List Function) := do
  let ts ← lex text profile
  members context ts.length ts

def parse (text : String) (context : Storage.Catalog := {}) (profile : Vive.C.Service.Profile := {}) : Option Function := do
  let [f] ← family text context profile | none
  return f

def unit (definitions : List String) (context : Storage.Catalog := {}) (profile : Vive.C.Service.Profile := {}) :=
  definitions.flatMap (fun d => (family d context profile).getD [])

def catalog (declarations : List String) (profile : Vive.C.Service.Profile := {}) : Storage.Catalog :=
  declarations.foldl (fun seen raw =>
    if let some ts := lex raw profile then Cleanup.declarations seen ts else seen)
    {types := Storage.initial profile.observe,observed := profile.observe}

def hasWalker (u : C.TranslationUnit) :=
  u.declarations.any (fun t => (t.splitOn "static void vv_drop_walk(").length > 1)

def linked (u : C.TranslationUnit) (context : Storage.Catalog) (profile : Vive.C.Service.Profile := {}) : Definitions :=
  let workers := unit u.definitions context profile
  if hasWalker u then
    let extra := u.declarations.flatMap (fun d => (lex d profile).elim [] (Recursive.helpers context))
    (workers++extra).map Recursive.link
  else workers

def catalogOfUnit (u : C.TranslationUnit) (profile : Vive.C.Service.Profile := {}) : Storage.Catalog :=
  {catalog u.declarations profile with searches := Views.Search.Parser.kernels u.definitions}

def translationAt (u : C.TranslationUnit) (profile : Vive.C.Service.Profile) :=
  linked u (catalogOfUnit u profile) profile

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
