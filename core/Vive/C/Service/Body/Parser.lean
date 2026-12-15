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
  let source ← linkage tokens
  let (h,.symbol "{" :: tail) ← signature source | none
  guard (!h.reserved)
  let (vars,literals,ts) := locals h.params.length tail
  let (pre,ts) := (prologue (h.params++vars) ts).getD (none,ts)
  let read := fun vs ts => forkBlock helpers vs ts <|> block vs ts
  let entries := Scalar.Parser.labelled read (skipUnlabelled := true)
  let plain := (Scalar.Parser.enter h.name h.params vars 0 ts).bind
    (Scalar.Parser.readBody Variable.name entries source)
  let (w,tempCount) ← plain <|> readControl h.name h.params vars ts (read (h.params++vars))
  guard (workerName w.name && allDistinct (w.vars.map Variable.slot))
  return {symbol := w.name,proc := dispatch w pre,signed := h.signed,banked := h.banked,literals,tempCount}

def firstFunction (level : Nat) (seen : Tokens) : Tokens → Option (Tokens × Tokens)
  | [] => none
  | tok::rest =>
    if tok == .symbol "}" && level == 1 then some ((tok::seen).reverse,rest) else
    let height := if tok == .symbol "{" then level+1 else if tok == .symbol "}" then level-1 else level
    firstFunction height (tok::seen) rest

private def members (catalog : Storage.Catalog) : Fuel → Tokens → Option (List Function)
  | .done,_ => none
  | .more next,ts => do
    let (helpers,ts) ← trampolines ts
    let (fn,rest) ← firstFunction 0 [] ts
    let w := { (← worker helpers fn) with catalog }
    if rest.isEmpty then return [w]
    if let some f := forwarding w rest then return [f]
    return w :: (← members catalog (next ()) rest)

def selectedFamily (context : Storage.Catalog) (text : String) : Option (List Function) := do
  let ts ← tokens text
  members context (.length ts) ts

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
  layouts (declarations.filterMap (declaration profile)) profile.observe

def hasWalker (u : C.TranslationUnit) :=
  u.declarations.any fun text =>
    (text.splitOn "static void ").tail.any fun decl =>
      let name := unscoped (decl.takeWhile (· != '('))
      name == "vv_drop_walk" || name == "drop_walk"

def catalogOf (u : C.TranslationUnit) (src : Selection) : Storage.Catalog :=
  {layouts src.declarations src.observe with searches := Views.Search.Parser.kernels u.definitions}

def catalogOfUnit (u : C.TranslationUnit) (profile : Vive.C.Service.Profile := {}) := catalogOf u (select u profile)

/-- Attach the generated destructor walker after parsing the workers. -/
def linkWorkers (u : C.TranslationUnit) (src : Selection) (context : Storage.Catalog)
    (workers : Definitions) : Definitions :=
  if hasWalker u then
    let extra := src.declarations.flatMap (fun text => (tokens text).elim [] (Recursive.helpers context))
    (workers++extra).map Recursive.link
  else workers

def compile (u : C.TranslationUnit) (src : Selection) : Definitions :=
  let context := catalogOf u src
  let workers := src.definitions.flatMap (fun text => (selectedFamily context text).getD [])
  linkWorkers u src context workers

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

namespace Selection

private abbrev Header := Bool × List String
private def rowsOf (catalog : C.Storage.Catalog) (text : String) :=
  (selectedFamily catalog text).getD []

private abbrev Workers (catalog : C.Storage.Catalog) :=
  Std.DHashMap String fun text => {rows : Definitions // rows = rowsOf catalog text}

/-- Reassemble the original list in order. Each hit includes a proof that it
    equals a fresh parse of that worker under this catalog. -/
private def workers (catalog : C.Storage.Catalog) (seen : Workers catalog) : (texts : List String) →
    {ds : Definitions // ds = texts.flatMap (rowsOf catalog)} × Workers catalog
  | [] => (⟨[],rfl⟩,seen)
  | text::ts =>
    let (head,seen) := match seen.get? text with
      | some found => (found,seen)
      | none =>
        let fresh : {ds // ds = rowsOf catalog text} := ⟨_,rfl⟩
        (fresh,seen.insert text fresh)
    let (tail,seen) := workers catalog seen ts
    (⟨head.val ++ tail.val,by rw [List.flatMap_cons,head.property,tail.property]⟩,seen)

/-- Each preprocessed declaration set and disclosure mode have a fixed type
    environment. Targets can share a worker even when another worker differs. -/
private structure Sources (u : C.TranslationUnit) (goal : Selection → Definitions → Type) (h : Header) where
  catalog : C.Storage.Catalog
  source : catalog = catalogOf u ⟨h.1,h.2,[]⟩
  parsed : Workers catalog := {}
  checked : Std.DHashMap (List String) fun texts =>
    let key := Selection.mk h.1 h.2 texts
    goal key (compile u key) := {}

abbrev Cache (u : C.TranslationUnit) (goal : Selection → Definitions → Type) :=
  Std.DHashMap Header (Sources u goal)

/-- Reuse a certificate for an identical selection. A changed worker can
    still share its catalog and the other parsed definitions. -/
def Reader.verify (input : Reader u) {goal : Selection → Definitions → Type}
    (test : ∀ key ds, Except String (goal key ds)) (p : C.Service.Profile) :
    StateT (Cache u goal) (Except String) (goal (select u p) (compile u (select u p))) := fun cache => do
  let key := input.read p
  have chosen : key = select u p := input.same p
  let h := (key.observe,key.declarations)
  let src : Sources u goal h := match cache.get? h with
    | some found => found
    | none => {catalog := catalogOf u key,source := rfl}
  if let some hit := src.checked.get? key.definitions then return (chosen ▸ hit,cache)
  let (ds,parsed) := workers src.catalog src.parsed key.definitions
  let linked := linkWorkers u key src.catalog ds.val
  have same : linked = compile u key := by
    have fromUnit : src.catalog = catalogOf u key := src.source
    simp only [linked,ds.property,fromUnit]
    rfl
  let result ← test key linked
  let checked := same ▸ result
  return (chosen ▸ checked,cache.insert h {src with parsed,checked := src.checked.insert key.definitions checked})

end Selection

end Vive.C.Service.Body.Parser
