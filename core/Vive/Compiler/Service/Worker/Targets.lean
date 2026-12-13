-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Orders
import Vive.Compiler.Service.Worker.Channel
import Vive.Compiler.Service.Worker.Threads
import Vive.Compiler.Service.Worker.Transaction
import Vive.Compiler.Service.Worker.Grants
import Vive.C.Service.Body.Origin

/-!
# Across native preprocessing targets

A profile selects the actual branch of each preprocessor conditional
in the unit. Both the parsed main and the parsed definitions must
correspond to that profile. Two profiles inducing equal worker models
may share the same order certificate. The main is read separately
under each profile.
-/
namespace Vive.Compiler.Service.Worker.Targets

open Core
open C.Service (Profile Response Report)
open C.Service.Body.Scheduling (Granularity)
open C.Service.Body.Parser (Selection select)
variable {c : Product p trusted opts}

/-- Inlining lets the order and history checks share the same parsed definitions. -/
@[inline] def fromSelection (u : C.TranslationUnit) (src : Selection) : Backend :=
  ⟨src.observe,C.Service.Body.Parser.compile u src⟩

def backendFor (u : C.TranslationUnit) (target : Profile) := fromSelection u (select u target)

theorem portable (u : C.TranslationUnit) : backendFor u {} = backend u := rfl

def schedule : Granularity → C.Service.Body.Scheduling.Profile
  | .label => {}
  | .effect => .fine

/-- Each optional history checks the same parsed entry as the order
certificate. Pthread origins also refer to this selection's exact text. -/
structure Pair (c : Product p trusted opts) (model : Backend) (texts : List String) where
  order : Orders c model
  effects : Orders c model .fine
  creation : Creation c model .fine
  threads? : Option (PLift (Threads.Certificate model.defs order.image.body texts))
  channel? : Option (PLift (Channel.Certificate model.defs order.image.body))
  transaction? : Option (PLift (Transaction.Certificate model.defs order.image.body))

def Pair.use (v : Pair c model texts) : (kind : Granularity) → Orders c model (schedule kind)
  | .label => v.order
  | .effect => v.effects

structure Evidence (c : Product p trusted opts) (target : Profile)
    extends Pair c (backendFor c.unit target) (select c.unit target).definitions where
  preprocessed : ∀ img : Wrapper.Image c.unit c.workers target.observe, C.Service.Parser.wrapperAt img.text target = .ok img.body

abbrev Selected (c : Product p trusted opts) (key : Selection) :=
  Pair c (fromSelection c.unit key) key.definitions

open C.Service.Body (Definitions)
open C.Service.Body.Parser (catalogOf selectedFamily linkWorkers)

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
private structure Sources (c : Product p trusted opts) (h : Header) where
  catalog : C.Storage.Catalog
  source : catalog = catalogOf c.unit ⟨h.1,h.2,[]⟩
  parsed : Workers catalog := {}
  checked : Std.DHashMap (List String) fun texts => Selected c ⟨h.1,h.2,texts⟩ := {}

private abbrev Cache (c : Product p trusted opts) := Std.DHashMap Header (Sources c)

private def cached (c : Product p trusted opts) (answers : Responses c.graph) (key : Selection) (cache : Cache c) :
    Result (Selected c key × Cache c) := do
  let h := (key.observe,key.declarations)
  let src : Sources c h := match cache.get? h with
    | some found => found
    | none => {catalog := catalogOf c.unit key,source := rfl}
  if let some hit := src.checked.get? key.definitions then return (hit,cache)
  let (ds,parsed) := workers src.catalog src.parsed key.definitions
  let m : Backend := ⟨key.observe,linkWorkers c.unit key src.catalog ds.val⟩
  have same : m = fromSelection c.unit key := by
    have fromUnit : src.catalog = catalogOf c.unit key := src.source
    simp only [m,ds.property,fromUnit]
    rfl
  let labels ← Worker.checkOrders c m {} answers
  let main := labels.image.body
  let pthreads := Threads.inspection m.defs main key.definitions
  let protocols := (Channel.inspection m.defs main).zip (Transaction.inspection m.defs main)
  let (effects,creation,threads,fifo,txn) ← Worker.checkEffects c m labels.image (pthreads.zip protocols) answers
  let pair := Pair.mk labels effects creation threads fifo txn
  let checked := cast (congrArg (fun b => Pair c b key.definitions) same) pair
  return (checked,cache.insert h {src with parsed, checked := src.checked.insert key.definitions checked})

/-- Normalize the worker sources and the caller once. Every valid
    caller image names the sole entry in the unit. -/
private structure Input (unit : C.TranslationUnit) (g : Checked) extends Selection.Reader unit where
  answers : Responses g
  main : Option C.Service.Parser.Lines
  source : main = (Wrapper.entries unit).head?.bind C.Preprocessor.sourceLines

private def check (c : Product p trusted opts) (input : Input c.unit c.graph) (target : Profile) (cache : Cache c) :
    Result (Evidence c target × Cache c) := do
  let (pair,cache) ← cached c input.answers (input.read target) cache
  let orders : Selected c (select c.unit target) := input.same target ▸ pair
  match found : C.Service.Parser.wrapperLines (input.main.bind target.preprocessLines) with
  | .error msg => throw msg
  | .ok wrapper =>
    if ok : wrapper = orders.order.image.body then
      let pf := found.trans (congrArg Except.ok ok)
      return (⟨orders,fun img => by
        rw [input.source,img.unique] at pf
        have body := Option.some.inj (orders.order.image.shape.symm.trans img.shape)
        exact pf.trans (congrArg Except.ok body)⟩,cache)
    throw "the service caller differs under the requested preprocessing profile"

abbrev Family (c : Product p trusted opts) := (profile : Profile) → Evidence c profile

private def each (c : Product p trusted opts) (input : Input c.unit c.graph) (seen : Cache c) :
    (xs : List Profile) → Result (∀ profile ∈ xs, Evidence c profile)
  | [] => .ok (fun _ mem => False.elim (List.not_mem_nil mem))
  | x::xs => do
    let (here,seen) ← (check c input x seen).mapError (x.name ++ ": " ++ ·)
    let rest ← each c input seen xs
    return fun k h => if eq : x = k then eq ▸ here else rest k ((List.mem_cons.mp h).resolve_left (Ne.symm eq))

def certify (c : Product p trusted opts) : Result (Family c) := do
  let main := (Wrapper.entries c.unit).head?.bind C.Preprocessor.sourceLines
  let input : Input c.unit c.graph := ⟨Selection.prepare c.unit,responses c.graph,main,rfl⟩
  let all ← each c input {} Profile.all
  return fun k => all k k.listed

theorem Evidence.invocation {target : Profile} (ev : Evidence c target) (kind : Granularity)
    (chosen : (ev.toPair.use kind).Offered ticks) (route : flags? p args = some flags)
    (parsed : Runtime.Service.RunOptions.parse {} flags = .ok cfg) (use_ : observe || Vive.Compiler.Service.selected p)
    (ok : (ev.toPair.use kind).image.body.environment = false ∨ env = true) (text_ : Vive.Compiler.reference p args = .ok text) :
    Vive.Compiler.executable p observe policy trusted opts = .ok c.unit ∧ (ev.toPair.use kind).image.text ∈ c.unit.definitions ∧
      C.Service.Parser.wrapperAt (ev.toPair.use kind).image.text target = .ok (ev.toPair.use kind).image.body ∧
      ∃ report k, Report.decode text = .ok report ∧
        ∀ n ≥ k, (ev.toPair.use kind).execute ticks env cfg n = .ok (Response.ordinary target.observe report) := by
  obtain ⟨a,b,c⟩ := (ev.toPair.use kind).invocation chosen route parsed use_ ok text_
  exact ⟨a,b,ev.preprocessed _,c⟩

end Vive.Compiler.Service.Worker.Targets
