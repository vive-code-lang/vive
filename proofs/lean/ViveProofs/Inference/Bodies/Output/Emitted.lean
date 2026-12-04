-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Output.Requests
import ViveProofs.Inference.Bodies.Output.Contract
import ViveProofs.Inference.Templates.Sources

/-! Every emitted contract in the ordinary profile has exactly
    the principal positions of its joint source typings. The
    output retains the resolved declarations in source order. -/
namespace ViveProofs.Inference.Bodies.Output
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification)
open Setup (Known Admissible)
open ViveProofs.Effects.Generation (Sequence)

structure Contracts (work : Array Work) (fixed : Setup.Answer) (fs : Array CheckedFunction) : Prop where
  aligned : Aligned work fs
  labels : ∀ w ∈ work, ∀ f ∈ fs, f.decl.name.text = w.decl.name.text → f.params.toList.map Prod.fst = Group.names w
  positions : ∀ f ∈ fs, ∀ i t, (Persistence.positions f)[i]? = some t ↔ fixed (f.decl.name.text,i) t

def Principal (s : Headers.Schema) (work : Array Work) (answer : Setup.Answer) (fs : Array CheckedFunction) :=
  Admissible s work answer ∧ Contracts work (Setup.Required s work answer) fs

/-- Source observations at the boundary between shared solving and finalization. -/
structure Evidence (s : Headers.Schema) (work : Array Work) (answer : Setup.Answer) (q : Problem) : Prop where
  valid : Admissible s work answer
  answers : Known q = Setup.Required s work answer
  names : Named work q
  empty : q.templateCalls = #[]

def Verifies (work : Array Work) (env : TypeEnv) (ts : Headers.Templates) (answer : Setup.Answer) :=
  ∀ {ext rows q}, Setup.Computes work env ext ts rows q → Evidence (specification work env ts) work answer q

theorem verifies (supply : Headers.Supplies work env ts answer) (src : Setup.Profile (specification work env ts) work answer) :
    Verifies work env ts answer :=
  fun run => ⟨((Setup.computes_iff supply src).mp ⟨_,_,run⟩).2,Setup.principal supply src run,
    names supply src run,empty supply src run⟩

theorem Evidence.emits (e : Evidence s work answer q) (run : Setup.Computes work env ext ts rows q)
    (release : Parser.Reads (emitAll ts rows) q fs z) : Principal s work answer fs := by
  change Parser.Reads (rows.mapM (Instances.emit {rows} ts)) q fs z at release
  have read := (emitting {rows} ts).success release
  have ans := (Setup.same_positions read.signatures read.answers).trans e.answers
  have order_ := aligned run release
  have values := (recorded (Sequence.array release)).2
  refine ⟨e.valid,order_,?_,?_⟩
  · intro w mem f hit key
    obtain ⟨sig,found,labels⟩ := e.names w mem
    have slot : z.signatures[f.decl.name.text]? = some sig := by rw [read.signatures,key,found]
    have eq := (values _ (Array.mem_toList.mpr hit)).params.names
    rw [Persistence.header_name slot] at eq
    exact eq.symm.trans labels
  · intro f hit i t
    obtain ⟨w,mem,eq⟩ := order_.original hit
    obtain ⟨sig,found,_⟩ := e.names w mem
    have slot : z.signatures[f.decl.name.text]? = some sig := by rw [read.signatures,location_key eq,found]
    rw [←ans,Known,recorded_position (values _ (Array.mem_toList.mpr hit)) slot]

theorem contracts (supply : Headers.Supplies work env ts answer) (src : Setup.Profile (specification work env ts) work answer)
    (run : Setup.Computes work env ext ts rows q) (release : Parser.Reads (emitAll ts rows) q fs z) :
    Principal (specification work env ts) work answer fs :=
  (verifies supply src run).emits run release

theorem released (verify : Verifies work env ts answer)
    (prep : prepare work env ext ts = .ok checker)
    (ok : Parser.Reads (solveGroup units work ts pub) checker.problem (fs,ns) z) :
    ∃ rows q, Setup.Computes work env ext ts rows q ∧ Parser.Reads (emitAll ts rows) q fs z := by
  rw [group_pass] at ok
  obtain ⟨_,u,load,ok⟩ := (Parser.reads_bind ..).mp ok
  obtain ⟨rows,q,build,ok⟩ := (Parser.reads_bind ..).mp ok
  have run : Setup.Computes work env ext ts rows q := ⟨checker,u,prep,load,build⟩
  have e := verify run
  obtain ⟨_,publish_,_⟩ := (publish_iff e.empty).mp ok
  exact ⟨rows,q,run,publish_⟩

theorem solved_with (verify : Verifies work env ts answer)
    (prep : prepare work env ext ts = .ok checker)
    (ok : Parser.Reads (solveGroup units work ts pub) checker.problem (fs,ns) z) :
    Principal (specification work env ts) work answer fs := by
  obtain ⟨_,_,run,release⟩ := released verify prep ok
  exact (verify run).emits run release

theorem solved (supply : Headers.Supplies work env ts answer) (src : Setup.Profile (specification work env ts) work answer)
    (prep : prepare work env ext ts = .ok checker) (ok : Parser.Reads (solveGroup units work ts pub) checker.problem (fs,ns) z) :
    Principal (specification work env ts) work answer fs :=
  solved_with (verifies supply src) prep ok

open Vive.Core.Result (bind_ok)
open Inference.Templates (schema schemes)

theorem checked_rows (ok : checkPrepared units env ext pub = .ok out)
    (verify : Verifies (workList units) env (schemes units) answer) :
    ∃ rows q z, Setup.Computes (workList units) env ext (schemes units) rows q ∧
      Parser.Reads (emitAll (schemes units) rows) q out.functions z := by
  have ts := (Inference.Templates.prepared_schemes ok).1
  unfold checkPrepared at ok
  obtain ⟨_,got,ok⟩ := bind_ok ok
  cases Except.ok.inj (got.symm.trans ts)
  obtain ⟨checker,prep,ok⟩ := bind_ok ok
  obtain ⟨⟨⟨fs,ns⟩,z⟩,run,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  obtain ⟨rows,q,build,release⟩ := released verify prep (Parser.finish_iff.mp run)
  exact ⟨rows,q,z,build,release⟩

theorem checked_with (ok : checkPrepared units env ext pub = .ok out)
    (verify : Verifies (workList units) env (schemes units) answer) :
    Principal (schema units env) (workList units) answer out.functions := by
  obtain ⟨_,_,_,run,release⟩ := checked_rows ok verify
  exact (verify run).emits run release

theorem checked (ok : checkPrepared units env ext pub = .ok out)
    (supply : Headers.Supplies (workList units) env (schemes units) answer)
    (src : Setup.Profile (schema units env) (workList units) answer) :
    Principal (schema units env) (workList units) answer out.functions :=
  checked_with ok (verifies supply src)

def proposed (units : Array (String × ParsedModule)) (env : TypeEnv) := Setup.initialAnswer (schema units env) (workList units)
def Profile (units : Array (String × ParsedModule)) (env : TypeEnv) :=
  Headers.Guarded.Covered (schema units env) (Headers.declarations (workList units)) ∧
    Setup.Profile (schema units env) (workList units) (proposed units env)

theorem principal (ok : checkPrepared units env ext pub = .ok out) (profile : Profile units env) :
    Principal (schema units env) (workList units) (proposed units env) out.functions :=
  checked ok profile.1.supplies profile.2

end ViveProofs.Inference.Bodies.Output
