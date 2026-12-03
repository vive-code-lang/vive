-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Prepared
import Vive.Compiler.Correspondence.Lexical.Borrowed.Effects

/-! A call family relates the logical inputs of each declaration to a
    selected worker. Its interface includes the ordered word and view
    formals, preserved loan descriptors and the complete result shape. -/
namespace Vive.Compiler.Correspondence.Lexical.Borrowed
open Core Core.Reference Region.Reference

structure Family where
  program : Program
  graph : Checked
  symbol : String → String
  members : List String
  denials : Denials := []

def Family.routes (b : Family) : Routes.Table := Routes.fromGraph b.graph (b.members.map b.symbol)

def Definition.profile (d : Definition) (b : Family) (key : String) : Profile :=
  let name := b.symbol key
  ⟨name,d.decl.params.length,d.decl.params,d.decl.body.result,Routes.admits b.graph name⟩

def Family.imports (f : Family) (d : Definition) : Imports where
  access := d.decl.params.access
  routes := f.routes
  region := f.graph.procs.foldl (fun acc q => acc + q.code.size + 1) 0
  tasks := true
  denials := f.denials
  lookup := fun req => match req with
    | .procedure n loans => do
      let key ← d.resolve n
      if key ∈ f.members then
        let v ← f.program key
        if d.decl.params.lends v.decl.params loans then return v.profile f key
      none
    | .launch .. | .access .. => none

structure Member (b : Family) (key : String) where
  listed : key ∈ b.members
  defn : Definition
  body : b.program key = some defn
  proc : CheckedProc
  selected : Machine.findProc b.graph (b.symbol key) = .ok proc
  internal : proc.decl.nativeLeaf = none
  valid : Verified defn.decl proc (b.imports defn)

abbrev Member.profile (m : Member b key) := m.defn.profile b key
def Family.Closed (b : Family) := ∀ key ∈ b.members, Nonempty (Member b key)

def Family.serial (b : Family) (policy : RunPolicy) := {b with program := b.program.serial policy b.denials}

def Member.serial (m : Member b key) (policy : RunPolicy) : Member (b.serial policy) key :=
  ⟨m.listed,m.defn,m.body,m.proc,m.selected,m.internal,m.valid⟩

theorem Family.Closed.serial {b : Family} (h : b.Closed) (policy : RunPolicy) : (b.serial policy).Closed :=
  fun key listed => by
    obtain ⟨m⟩ := h key listed
    exact ⟨m.serial policy⟩

theorem Family.Closed.imported {b : Family} (ok : b.Closed) (h : b.imports d req = some sig) :
    ∃ n ls key, req = .procedure n ls ∧ d.resolve n = some key ∧ ∃ m : Member b key, d.decl.params.lends m.profile.params ls ∧ m.profile = sig := by
  cases req with
  | launch | access => cases h
  | procedure n ls =>
    cases r : d.resolve n <;> simp [Family.imports,r] at h
    rename_i key
    obtain ⟨m⟩ := ok key h.1
    refine ⟨n,ls,key,rfl,r,m,?_⟩
    simpa [m.body,Member.profile,Definition.profile] using h.2

def Member.frame (m : Member b key) (args : Actuals) := start m.proc args m.profile.result.width

def output (sig : Profile) (args : Actuals) (value : Option Packet) (slots : Slots) :=
  published sig.arity sig.result value slots ∧ returned args slots

def Member.explains (m : Member b key) (behavior : Behavior) (xs : Actuals) (world : World σ) (stop : Machine.Stop) (next : World σ) :=
  ∃ value slots, behavior key xs world.1 value next.1 ∧ next.2 = world.2 ∧
    stop = .returned value.isSome slots ∧ output m.profile xs value slots

abbrev Member.correct {σ : Type} (m : Member b key) := m.explains (σ := σ) b.program.produces

def Family.restrict (b : Family) (behavior : Behavior) : Contract σ :=
  fun f mem a stop next z => ∀ {key} (m : Member b key) xs, (m.profile.params.read xs).isSome →
    f = m.frame xs → m.explains behavior xs (mem,a) stop (next,z)

abbrev Family.correct (b : Family) : Contract σ := b.restrict b.program.produces

theorem Family.restrict_mono {b : Family} (h : includes r s) : entails (b.restrict (σ := σ) r) (b.restrict s) := by
  intro f m a stop out z ok key member xs valid eq
  obtain ⟨x,v,run,same⟩ := ok member xs valid eq
  exact ⟨x,v,h run,same⟩

theorem Member.invoked {b : Family} (m : Member b key) (h : entails calls (b.restrict r))
    (xs_ : (m.profile.params.read xs).isSome)
    (ran : Invoked b.graph oracle calls (b.symbol key) (callArgs xs m.profile.result.width) a stop z) :
    m.explains r xs a stop z := by
  cases ran with
  | internal found _ r => cases Except.ok.inj (found.symm.trans m.selected); exact h r m xs xs_ rfl
  | external found foreign _ => cases Except.ok.inj (found.symm.trans m.selected); simp [m.internal] at foreign

def Member.realizes (m : Member b key) (c : Contract σ) (xs : Actuals) (a : World σ) (v : Option Packet) (z : World σ) :=
  ∃ slots, c (m.frame xs) a.1 a.2 (.returned v.isSome slots) z.1 z.2 ∧ output m.profile xs v slots

def Family.offers (b : Family) (calls : Contract σ) (r : Behavior) :=
  ∀ {key} (m : Member b key) {xs mem v final host}, r key xs mem v final →
    m.realizes calls xs (mem,host) v (final,host)

theorem Member.reply {b : Family} (m : Member b key) (res : d.resolve n = some key)
    (allow : d.decl.params.lends m.profile.params ls)
    (got : m.profile.params.provide env (.procedure n ls) words = some args) :
    b.program.reply r d env ⟨.procedure n ls,words,value⟩ mem final ↔ r key args mem value final := by
  change m.defn.decl.params.supply env ls words = some args at got
  change d.decl.params.lends m.defn.decl.params ls = true at allow
  simp [Program.reply,res,m.body,allow,got]

def keepHost (reply : Region.Meaning Event Memory) : Responses σ := fun e a z => reply e a.1 z.1 ∧ z.2 = a.2

theorem trace_host {r : Region.Meaning Event Memory} (tr : Region.Trace (keepHost r) a log b) :
    Region.Trace r a.1 log b.1 ∧ b.2 = a.2 := by
  induction tr with
  | nil => exact ⟨.nil,rfl⟩
  | cons h _ ih => exact ⟨.cons h.1 ih.1,ih.2.trans h.2⟩

theorem supplyHost {r : Region.Meaning Event Memory} (tr : Region.Trace r a log b) :
    Region.Trace (keepHost r) (a,h) log (b,h) := by
  induction tr with
  | nil => exact .nil
  | cons h _ ih => apply Region.Trace.cons _ ih; exact ⟨h,rfl⟩

end Vive.Compiler.Correspondence.Lexical.Borrowed
