-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Prepared
import Vive.Compiler.Correspondence.Lexical.Borrowed.Closed

/-! A call family relates the logical inputs of each declaration to a
    selected worker. Its interface includes the ordered word and view
    formals, preserved loan descriptors and the complete result shape. -/
namespace Vive.Compiler.Correspondence.Lexical.Borrowed
open Core Core.Reference Region.Reference

structure Family (enabled := false) (arbiter : Option String := none) where
  program : Program
  graph : Checked
  symbol : String → String
  members : List String
  denials : Denials := []
  plans : Conventions := Convention.uniform
  reserved : Option String := none

variable {arbiter : Option String} {enabled : Bool} {plan : Convention} {b : Family enabled arbiter}

def Family.model (b : Family enabled arbiter) (oracle : Provider.Oracle σ) := b.program.on (.host enabled oracle arbiter)
def Family.admits (b : Family enabled arbiter) (oracle : Provider.Oracle σ) := Launch.supplies b.graph arbiter (enabled → HostFrame.conforms b.graph oracle)

theorem Family.internal (b : Family) : b.admits oracle := fun h => by cases h

def Family.routes (b : Family enabled arbiter) : Routes.Table := Routes.fromGraph b.graph (b.members.map b.symbol)

def Definition.profile (d : Definition) (b : Family enabled arbiter) (key : String) (plan : Convention) : Profile :=
  let name := b.symbol key
  ⟨name,d.decl.params.length,d.decl.params,d.decl.body.result,Routes.admits b.graph name,d.decl.requires plan.nominal,plan.encoding⟩

def Family.imports (f : Family enabled arbiter) (d : Definition) : Imports where
  access := d.decl.params.access
  routes := f.routes
  native := if enabled then HostFrame.visible f.graph f.reserved else HostFrame.empty
  region := f.graph.procs.foldl (fun acc q => acc + q.code.size + 1) 0
  tasks := true
  arbiter := arbiter
  denials := f.denials
  lookup := fun req => match req with
    | .procedure n loans => do
      let key ← d.resolve n
      if key ∈ f.members then
        let v ← f.program key
        if d.decl.params.lends v.decl.params loans then return v.profile f key (f.plans key)
      none
    | .foreign _ | .launch .. | .access .. => none

structure Member (b : Family enabled arbiter) (key : String) (plan : Convention := {}) where
  listed : key ∈ b.members
  defn : Definition
  body : b.program key = some defn
  proc : CheckedProc
  selected : Machine.findProc b.graph (b.symbol key) = .ok proc
  internal : proc.decl.nativeLeaf = none
  valid : Verified defn.decl proc (b.imports defn) plan.nominal plan.encoding

abbrev Member.profile (m : Member b key plan) := m.defn.profile b key plan
def Family.Closed (b : Family enabled arbiter) := ∀ key ∈ b.members, Nonempty (Member b key (b.plans key))

def Family.serial (b : Family enabled arbiter) (policy : RunPolicy) : Family enabled arbiter := {b with program := b.program.serial policy b.denials}

def Member.serial (m : Member b key plan) (policy : RunPolicy) : Member (b.serial policy) key plan :=
  ⟨m.listed,m.defn,m.body,m.proc,m.selected,m.internal,m.valid⟩

theorem Family.Closed.serial {b : Family enabled arbiter} (h : b.Closed) (policy : RunPolicy) : (b.serial policy).Closed :=
  fun key listed => by
    obtain ⟨m⟩ := h key listed
    exact ⟨m.serial policy⟩

theorem Family.Closed.imported {b : Family enabled arbiter} (ok : b.Closed) (h : b.imports d req = some sig) :
    ∃ n ls key, req = .procedure n ls ∧ d.resolve n = some key ∧ ∃ m : Member b key (b.plans key), d.decl.params.lends m.profile.params ls ∧ m.profile = sig := by
  cases req with
  | launch | access | foreign => cases h
  | procedure n ls =>
    cases r : d.resolve n <;> simp [Family.imports,r] at h
    rename_i key
    obtain ⟨m⟩ := ok key h.1
    refine ⟨n,ls,key,rfl,r,m,?_⟩
    simpa [m.body,Member.profile,Definition.profile] using h.2

def Member.frame (m : Member b key plan) (args : Actuals) := start m.proc args m.profile.width

def output (sig : Profile) (args : Actuals) (value : Option Packet) (slots : Slots) :=
  sig.encoding.present sig.arity sig.result value slots ∧ returned args slots

def Member.explains (m : Member b key plan) (behavior : Behavior (World σ)) (xs : Actuals) (world : World σ) (stop : Machine.Stop) (next : World σ) :=
  ∃ value slots, behavior key xs world value next ∧ stop = .returned (plan.encoding.flag value) slots ∧ output m.profile xs value slots

def Member.correct {b : Family} (m : Member b key plan) (xs : Actuals) (world : World σ) (stop : Machine.Stop) (next : World σ) :=
  ∃ value slots, b.program.produces key xs world.1 value next.1 ∧ next.2 = world.2 ∧
    stop = .returned (plan.encoding.flag value) slots ∧ output m.profile xs value slots

def Family.restrict (b : Family enabled arbiter) (behavior : Behavior (World σ)) : Contract σ :=
  fun f mem a stop next z => ∀ {key plan} (m : Member b key plan) xs, (m.profile.params.read xs).isSome →
    m.profile.accepts xs → f = m.frame xs → m.explains behavior xs (mem,a) stop (next,z)

abbrev Family.correct (b : Family enabled arbiter) (oracle : Provider.Oracle σ) : Contract σ :=
  b.restrict (b.model oracle).produces

theorem Family.restrict_mono {b : Family enabled arbiter} {r s : Behavior (World σ)} (h : includes r s) : entails (b.restrict (σ := σ) r) (b.restrict s) := by
  intro f m a stop out z ok key plan_ member xs valid domains eq
  obtain ⟨x,v,run,same⟩ := ok member xs valid domains eq
  exact ⟨x,v,h run,same⟩

theorem Member.invoked {b : Family enabled arbiter} (m : Member b key plan) (h : entails calls (b.restrict r))
    (xs_ : (m.profile.params.read xs).isSome) (domains : m.profile.accepts xs)
    (ran : Invoked b.graph oracle calls (b.symbol key) (callArgs xs m.profile.width) a stop z) :
    m.explains r xs a stop z := by
  cases ran with
  | internal found _ r => cases Except.ok.inj (found.symm.trans m.selected); exact h r m xs xs_ domains rfl
  | external found foreign _ => cases Except.ok.inj (found.symm.trans m.selected); simp [m.internal] at foreign

def Member.realizes (m : Member b key plan) (c : Contract σ) (xs : Actuals) (a : World σ) (v : Option Packet) (z : World σ) :=
  ∃ slots, c (m.frame xs) a.1 a.2 (.returned (plan.encoding.flag v) slots) z.1 z.2 ∧ output m.profile xs v slots

def Family.offers (b : Family enabled arbiter) (calls : Contract σ) (r : Behavior (World σ)) :=
  ∀ {key plan} (m : Member b key plan) {xs a v z}, m.profile.accepts xs → r key xs a v z → m.realizes calls xs a v z

theorem Member.reply {b : Family enabled arbiter} (m : Member b key plan) (oracle : Provider.Oracle σ) {r : Behavior (World σ)} (res : d.resolve n = some key)
    (allow : d.decl.params.lends m.profile.params ls)
    (got : m.profile.params.provide env (.procedure n ls) words = some args) :
    (b.model oracle).reply r d env ⟨.procedure n ls,words,value⟩ a z ↔ r key args a value z := by
  change m.defn.decl.params.supply env ls words = some args at got
  change d.decl.params.lends m.defn.decl.params ls = true at allow
  simp [Program.reply,Family.model,Program.on,res,m.body,allow,got]

end Vive.Compiler.Correspondence.Lexical.Borrowed
