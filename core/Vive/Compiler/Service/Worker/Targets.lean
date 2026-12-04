-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Orders
import Vive.Compiler.Service.Worker.Grants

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
variable {c : Product p trusted opts}

def backendFor (u : C.TranslationUnit) (target : Profile) : Backend :=
  ⟨target.observe,C.Service.Body.Parser.translationAt u target⟩

theorem portable (u : C.TranslationUnit) : backendFor u {} = backend u := rfl

structure Evidence (c : Product p trusted opts) (target : Profile) where
  order : Orders c (backendFor c.unit target)
  preprocessed : C.Service.Parser.wrapperAt order.image.text target = .ok order.image.body

/-- Cache the certificate by the actual storage, labels and disclosure
mode, allowing equal outputs of preprocessing to share the proof. -/
abbrev Cache (c : Product p trusted opts) := List ((model : Backend) × Orders c model)

private def find (m : Backend) : Cache c → Option (Orders c m)
  | [] => none
  | ⟨key,proof⟩::more => if h : key = m then some (h ▸ proof) else find m more

private def cached (c : Product p trusted opts) (m : Backend) (cache : Cache c) :
    Result (Orders c m × Cache c) := do
  if let some hit := find m cache then return (hit,cache)
  let x ← Worker.certify c m
  return (x,⟨m,x⟩::cache)

def check (c : Product p trusted opts) (target : Profile) (cache : Cache c := []) :
    Result (Evidence c target × Cache c) := do
  let (orders,cache) ← cached c (backendFor c.unit target) cache
  match found : C.Service.Parser.wrapperAt orders.image.text target with
  | .error msg => throw msg
  | .ok wrapper =>
    if ok : wrapper = orders.image.body then return (⟨orders,found.trans (congrArg Except.ok ok)⟩,cache)
    throw "the service caller differs under the requested preprocessing profile"

abbrev Family (c : Product p trusted opts) := (profile : Profile) → Evidence c profile

private def each (c : Product p trusted opts) (seen : Cache c) :
    (xs : List Profile) → Result (∀ profile ∈ xs, Evidence c profile)
  | [] => .ok (fun _ mem => False.elim (List.not_mem_nil mem))
  | x::xs => do
    let (here,seen) ← (check c x seen).mapError (x.name ++ ": " ++ ·)
    let rest ← each c seen xs
    return fun k h => if eq : x = k then eq ▸ here else rest k ((List.mem_cons.mp h).resolve_left (Ne.symm eq))

def certify (c : Product p trusted opts) (default_ : Orders c) : Result (Family c) := do
  let all ← each c [⟨_,default_⟩] Profile.all
  return fun k => all k k.listed

theorem Evidence.invocation {target : Profile} (ev : Evidence c target)
    (chosen : ev.order.Offered ticks) (route : flags? p args = some flags)
    (parsed : Runtime.Service.RunOptions.parse {} flags = .ok cfg) (use_ : observe || Vive.Compiler.Service.selected p)
    (ok : ev.order.image.body.environment = false ∨ env = true) (text_ : Vive.Compiler.reference p args = .ok text) :
    Vive.Compiler.executable p observe policy trusted opts = .ok c.unit ∧ ev.order.image.text ∈ c.unit.definitions ∧
      C.Service.Parser.wrapperAt ev.order.image.text target = .ok ev.order.image.body ∧
      ∃ report k, Report.decode text = .ok report ∧
        ∀ n ≥ k, ev.order.execute ticks env cfg n = .ok (Response.ordinary target.observe report) := by
  obtain ⟨a,b,c⟩ := ev.order.invocation chosen route parsed use_ ok text_
  exact ⟨a,b,ev.preprocessed,c⟩

end Vive.Compiler.Service.Worker.Targets
