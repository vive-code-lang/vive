-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Cells
import ViveProofs.Inference.Templates.Numeric
import ViveProofs.Inference.Templates.Names

/-! One production queue step looks up the exact nominal key.
    A hit records the calling site. A miss creates a closed private
    body, checks it and installs a solver signature with the closed
    nominal types. New requests have their own numeric restrictions. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (lifted)
open Persistence (Progress Across Interned)
open Elaboration.Templates (instantiate)

structure Usable (q : Problem) : Prop where
  ready : Ready q
  cached : Interned q.store

def freshName (plan : Instances) (key : Key) := generated key.1 plan.names.size

def created (start : Instances) (key : Key) (t : NumericTemplate) (row : Inferred) : Instances :=
  let name := freshName start key
  let origin := {source := t.decl, binder := t.binder.text, argument := key.2 : TemplateOrigin}
  { start with
    rows := start.rows.push row
    names := start.names.insert key name
    instantiated := start.instantiated.insert key.1
    origins := start.origins.insert name origin }

def key (r : TemplateCall) (a : Ty) : Key := (r.template.text, a)

inductive Issued (table : Table) (r : TemplateCall) (a : Ty) (start : Instances) (q : Problem) :
    Instances → Problem → Prop where
  | reused (cached : start.names[key r a]? = some name) (sigs : z.signatures = q.signatures)
      (queue : z.templateCalls = q.templateCalls) :
      Issued table r a start q (start.record r name) z
  | made (missing : start.names[key r a]? = none) (t : NumericTemplate) (lookup : table[r.template.text]? = some t)
      (row : Inferred) (path : row.work.path = t.path)
      (name : row.work.decl.name.text = freshName start (key r a))
      (source : Specialized q.env t a (freshName start (key r a)) row.work.decl)
      (sigs : z.signatures = q.signatures.insert (freshName start (key r a)) sig) (types : Contract z.store sig t a) :
      Issued table r a start q ((created start (key r a) t row).record r (freshName start (key r a))) z

theorem lookup_ok (ts : Table) (k : String) (ok : instantiate (ts.get! k) a name = .ok d) :
    ts[k]? = some (ts.get! k) := by
  obtain ⟨fn,_,decl,_⟩ := (instantiate_iff ..).mp ok
  simp only [Std.HashMap.get!_eq_getElem!, Std.HashMap.getElem!_eq_getD_default,
    Std.HashMap.getD_eq_getD_getElem?] at decl ⊢
  cases hit : ts[k]? <;> simp only [hit, Option.getD_none, Option.getD_some] at decl ⊢
  cases decl

theorem Instance.name {name : String} (h : Instance t a name d) : d.name.text = name :=
  let ⟨_, _, _, _, _, _, _, _, _, _, eq⟩ := h
  eq.symm ▸ rfl

private theorem read_request (ok : Reads (Calls.instanceArgument r) q t z) :
    (q.store.typeOf r.variable).1 = some t ∧ z.templateCalls = q.templateCalls := by
  obtain ⟨known_, rfl⟩ := (Persistence.known_reads ..).mp ok
  exact ⟨known_,rfl⟩

theorem Argument.grow (arg : Argument q r ty) (step : Across q z) : Argument z r ty :=
  ⟨by rw [step.env]; exact arg.1, fun σ sat => arg.2 σ (step.store σ sat)⟩

theorem resolve_issued {plan : Instances} (plans : Elaboration.Templates.collect units q.env pub = .ok ts) (ok : Usable q)
    (req : r ∈ q.templateCalls) (run : Reads (Instances.resolve units ts start r) q plan z) :
    Usable z ∧ ∃ a, Argument q r a ∧ Issued ts r a start q plan z := by
  have through := (Persistence.resolve run).across
  have cache := through.update.interned ok.cached
  unfold Instances.resolve at run
  obtain ⟨_, init, path, run⟩ := (reads_bind ..).mp run
  have init_ : Progress q init := by cases path; exact .fixed rfl rfl rfl rfl
  have initCalls : init.templateCalls = q.templateCalls := by cases path; rfl
  have initStore : init.store = q.store := by cases path; rfl
  obtain ⟨a, u, value, run⟩ := (reads_bind ..).mp run
  have seen := init_.then ((Persistence.instanceArgument_keeps r).success value)
  obtain ⟨typed, queue⟩ := read_request value
  rw [initStore] at typed
  obtain ⟨b, pick, num⟩ := ok.ready.numeric r req
  cases Option.some.inj (pick.symm.trans typed)
  have arg : Argument q r a := ⟨num, (Unification.known_iff ..).mp typed⟩
  cases hit : start.names[(r.template.text,a)]? <;> simp only [hit, pure_bind] at run
  case some name =>
    cases run
    exact ⟨⟨ok.ready.grow seen (queue.trans initCalls),cache⟩,a,arg,.reused hit seen.signatures (queue.trans initCalls)⟩
  case none =>
    let name := freshName start (key r a)
    let t := ts.get! r.template.text
    obtain ⟨d, built, make, run⟩ := (reads_bind ..).mp run
    have fresh : instantiate t a name = .ok d := lifted make
    have present := lookup_ok ts _ fresh
    obtain ⟨out, made, inst, fn, decl, types⟩ := specialize plans present arg.1 name
    cases Except.ok.inj (made.symm.trans fresh)
    simp only [decl, pure_bind] at run
    have here : Progress q _ := seen.then (Persistence.Preserving.success (by apply ViveProofs.Effects.Generation.Relates.lift) make)
    obtain ⟨sig, setup, header, run⟩ := (reads_bind ..).mp run
    have authored : Contract setup.store sig t a :=
      formals_closed header (here.update.interned ok.cached) (here.env.symm ▸ types)
    have before := here.then ((Persistence.formals_keeps _).success header)
    obtain ⟨_, installed, add, run⟩ := (reads_bind ..).mp run
    have after_ : Across setup installed := by cases add; exact .add ..
    have sigs : installed.signatures = setup.signatures.insert name sig := by cases add; rfl
    obtain ⟨row, _, read, run⟩ := (reads_bind ..).mp run
    obtain ⟨_,_,_,row_⟩ := Persistence.infer_input read
    have source := Persistence.generate_source row_
    have more := (Persistence.infer_keeps _).success read
    have makeQueue : built.templateCalls = u.templateCalls := by rw [lifted make] at make; cases make; rfl
    have prior : Ready installed := by
      have headers := congrArg Problem.templateCalls (Headers.formals_ok header).2
      have known_ := ok.ready.grow before (headers.trans (makeQueue.trans (queue.trans initCalls)))
      cases add
      exact ⟨known_.plain, known_.numeric⟩
    obtain ⟨_, _, solve, run⟩ := (reads_bind ..).mp run
    have usable := prior.solved more solve
    have later := more.then (Persistence.solve_keeps.success solve)
    cases run
    refine ⟨⟨usable, cache⟩, a, arg, .made hit t present row ?_ ?_ ?_ ?_ (authored.grow (after_.store.then later.store))⟩
    · rw [source]
    · rw [source]
      exact inst.name
    · rw [source]
      exact ⟨inst,fn,decl,types⟩
    · rw [later.signatures, sigs, before.signatures]

end ViveProofs.Inference.Templates
