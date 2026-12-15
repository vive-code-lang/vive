-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Captured
import ViveProofs.Renderer.Views.ABI.Loans
import ViveProofs.Renderer.Views.ABI.Results
import ViveProofs.Renderer.Views.Packed.Host

/-! A public pointer entry may pass pointers to live word inputs. Load
    them in pointer order and identify the final contents from the
    worker slots on either exit. This is a sequential call model. -/
namespace ViveProofs.Renderer.Views.ABI.Edits
open Vive Vive.Core Reference
open C.Views (Admitted Heap)
open C.Views.Public (Edits Wrapper)
open Compiler.Rendered.Views (Editor)
open Renderer.Optimization (Observation Completed)

def capture (e : Edits) (h : Caller) (heap : Heap) : Option (List C.Views.Value) :=
  e.slots.zipIdx.foldlM (fun xs (slot,j) => do
    let x ← h.read j heap
    return xs.set slot (.word x)) h.inputs

def targets (e : Edits) (ok : Bool) :=
  e.slots ++ if ok then e.sources ++ (List.range e.call.outputs.length).map (e.call.inputs.length+·) else []

def finish (e : Edits) (h : Caller) : C.Views.Status → ABI.Result
  | .returned ok slots heap =>
    match ((targets e ok).mapM (C.Views.readWord slots)).bind (fun xs => publish h xs heap) with
    | some out => .returned (.flag (e.call.status.accepts (if ok then 1 else 0))) out
    | none => .undefined
  | .running _ => .running
  | .undefined => .undefined

def call (e : Edits) (texts : List String) (helpers : C.Views.Helpers)
    (fuel : Nat) (h : Caller) (heap : Heap) (host := C.Views.Packed.portable) : ABI.Result :=
  if e.admit h.addresses helpers then
    match capture e h heap with
    | none => .undefined
    | some inputs => finish e h (invoke e.call texts fuel {h with inputs} heap host)
  else .returned (.flag false) heap

def run (product : C.Export) (clang : Bool) (header : String) (macros : C.Scalar.Helpers)
    (fuel : Nat) (h : Caller) (heap : Heap) (host := C.Views.Packed.portable) : ABI.Result :=
  let texts := product.unit.definitions
  match (C.Views.Public.lastDefinition texts).bind C.Views.Public.Parser.editWords,C.Views.Runtime.Parser.library clang header with
  | some e,some lib => call e texts (lib.link macros) fuel h heap host
  | _,_ => .undefined

theorem host (product clang header macros fuel h heap profile) :
    run product clang header macros fuel h heap profile = run product clang header macros fuel h heap := by
  simp only [run,call,invoke,C.Views.Program.launch,Packed.execute profile]

def admitted (e : Edits) (h : Caller) := e.aligned h.addresses ∧ Admitted h.addresses e.ranges.regions

structure Supplied (e : Edits) (h : Caller) (m : Memory) : Prop where
  args : Operands e.call h m
  words : Objects h e.ranges.outputs.length m.regions
  initial : capture e h m.regions = some h.inputs
  good : admitted e h

section Worker

variable {source : Checked} {root sym header : String} {output : Core.Result C.Export} {clang : Bool}
variable (a : Editor source root sym output) (rt : C.Views.Runtime.Checked clang header) (macros : C.Scalar.Helpers)
variable {h : Caller} {m final : Memory} {obs : Observation} {reply : Reply} {heap : Heap} {fuel : Nat}

include rt in
theorem preflight : a.header.admit h.addresses (rt.library.link macros) ↔ admitted a.header h := by
  exact a.header.linked a.checks (Runtime.linked rt macros) h.addresses

include rt in
theorem rejected (bad : ¬ admitted a.header h) :
    run a.product clang header macros fuel h heap = .returned (.flag false) heap := by
  simp [run,call,a.last,a.parsed,rt.parsed,preflight a rt macros,bad]

private theorem subset : a.header.call.regions ⊆ a.header.ranges.regions := by
  have mode : a.header.ranges.byValue = false := a.pointers
  simp only [Wrapper.regions,C.Views.regions,mode,a.pointers,Bool.false_eq_true,↓reduceIte]
  intro v in_
  rcases List.mem_append.mp in_ with input | out
  · exact List.mem_append_left _ input
  · obtain ⟨j,within,rfl⟩ := List.mem_map.mp out
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨j,?_,rfl⟩
    simp [List.mem_range,C.Views.Public.Edits.ranges] at *
    omega

private theorem entry (ok : Supplied a.header h m) :
    a.body.Entry m (h.logical a.header.call.outputs.length) (h.actuals a.header.call.outputs.length) := by
  have ad : Admitted h.addresses a.header.call.regions :=
    ⟨fun v hv => ok.good.2.fits v (subset a hv),
      fun v hv w hw => ok.good.2.separate v (subset a hv) w (subset a hw)⟩
  exact ok.args.body ad a.body (signature a.original.1) (signature a.target.1) a.arguments

include rt in
private theorem entered (ok : Supplied a.header h m) :
    run a.product clang header macros fuel h m.regions = finish a.header h
      (C.Views.Program.invoke a.product.unit.definitions a.header.call.target fuel (h.actuals a.header.call.outputs.length) m.regions) := by
  have pass := (preflight a rt macros).mpr ok.good
  simp [run,call,a.last,a.parsed,rt.parsed,pass,ok.initial,invoke,a.body.image.resolved,a.arguments,
    C.Views.Program.invoke,C.Views.Program.resolved]

def words (e : Edits) (b : Bool) (raw : List (Option Reference.Value)) := (targets e b).map (field raw)

private theorem capacity (e : Edits) (b) (raw) : (words e b raw).length ≤ e.ranges.outputs.length := by
  cases b <;> simp [words,targets,Edits.slots,Edits.sources,Edits.ranges] <;> omega

inductive Effect (e : Edits) (h : Caller) (m : Memory) : Observation → Memory → ABI.Reply → Heap → Prop where
  | completed {final : Memory} {heap : Heap}
      (same : ∀ i v, i ∈ targets e b → i ∈ e.captures → h.inputs[i]? = some (.word v) → field raw i = v)
      (live : ∀ i ∈ targets e b, raw[i]? = some (some (.word (field raw i))))
      (worker : Interleaving.Confined (writable e.ranges h) m final)
      (store : publish h (words e b raw) final.regions = some heap)
      (writes : Writes h (words e b raw) (positions (words e b raw).length) final.regions heap) :
      Effect e h m (some (b,raw)) final (.flag b) heap

theorem Effect.read (out : Effect e h m (some (b,raw)) final reply heap)
    (arg : (targets e b)[j]? = some i) :
    raw[i]? = some (some (.word (field raw i))) ∧ h.read j heap = some (field raw i) := by
  obtain ⟨bound,at_⟩ := List.getElem?_eq_some_iff.mp arg
  cases out
  rename_i live _ _ wrote
  refine ⟨live i (by rw [←at_]; exact List.getElem_mem _),?_⟩
  simpa [words,bound,at_] using wrote.read (i:=j) (by simpa [words] using bound)

theorem Effect.captured (out : Effect e h m (some (b,raw)) final reply heap)
    (at_ : (targets e b)[j]? = some i) (captured : i ∈ e.captures) (input : h.inputs[i]? = some (.word v)) :
    h.read j heap = some v := by
  have read := out.read at_
  cases out
  rename_i same _ _ _ _
  rw [read.2,same i v (List.mem_of_getElem? at_) captured input]

theorem Effect.transferred (out : Effect a.header h m (some (true,raw)) final reply heap)
    (takes : a.header.sources ≠ []) (at_ : ((a.body.original.decl.hostResults []).yes.map Prod.snd)[j]? = some i)
    (input : h.inputs[i]? = some (.word v)) : h.read j heap = some v := by
  obtain ⟨edits,stages,order,_⟩ := a.original.2.2.1.resolve_left takes
  rw [←order] at at_
  apply out.captured _ _ input
  · simpa [targets,edits,stages] using at_
  · exact List.mem_append_right _ (List.mem_of_getElem? at_)

theorem Effect.kept (out : Effect a.header h m (some (b,raw)) final reply heap)
    (ad : admitted a.header h) (mem : v ∈ a.header.ranges.regions)
    (other : ∀ j < (targets a.header b).length, v ≠ .result j)
    (inside : i < (v.range h.addresses).size.toNat) (ptr : h.coord v i = some p) :
    p.load? heap = p.load? final.regions := by
  cases out
  rename_i _ _ _ wrote
  apply wrote.kept
  intro k member same
  obtain ⟨pos,lane⟩ := position_iff.mp member
  have upper := Nat.lt_of_lt_of_le pos (capacity a.header b raw)
  have left := resultIn (w:=a.header.ranges) a.pointers upper
  exact other k.1 (by simpa [words] using pos) (exclusive ad.2 left mem rfl lane inside same ptr).1.symm

theorem Effect.refused (out : Effect a.header h m (some (false,raw)) final reply heap)
    (ad : admitted a.header h) (lower : a.header.slots.length ≤ j) (upper : j < a.header.ranges.outputs.length)
    (byte : i < 8) (ptr : h.loc (j,i) = some p) : p.load? heap = p.load? m.regions := by
  have mem := resultIn (w:=a.header.ranges) a.pointers upper
  have other : ∀ k < (targets a.header false).length, C.Views.Region.result j ≠ .result k := by
    simp [targets]; omega
  have kept := Effect.kept a out ad mem other byte ptr
  cases out
  rename_i _ worker _ _
  exact kept.trans (preserved ad.2 worker mem (by simp) byte ptr)

private theorem exposure (ok : Supplied a.header h m) (body : a.body.represents b c obs final)
    (ran : C.Views.Program.invoke a.product.unit.definitions a.header.call.target fuel
      (h.actuals a.header.call.outputs.length) m.regions = .returned b c final.regions)
    (changes : Interleaving.Confined (footprint a.body.image.definition.worker.params (h.actuals a.header.call.outputs.length)) m final) :
    ∃ reply heap, finish a.header h (.returned b c final.regions) = .returned reply heap ∧
      Effect a.header h m obs final reply heap := by
  have value : ∃ xs, obs = some (b,xs) := by
    obtain ⟨_,eq,_⟩ := body
    exact ⟨_,eq.symm⟩
  obtain ⟨raw,rfl⟩ := value
  have ready : ∀ i ∈ targets a.header b, raw[i]? = some (some (.word (field raw i))) ∧
      C.Views.readWord c i = some (field raw i) := by
    intro i mem
    rcases List.mem_append.mp mem with edit | staged
    · have live := a.target.2.2.2 i edit
      cases found : a.body.image.proc.decl.args[i]? with
      | none => simp [found] at live
      | some s =>
        simp [found] at live
        exact received body found live.1.1 (by cases b <;> first | exact live.2 | exact live.1.2)
    · cases b
      · simp at staged
      simp only [↓reduceIte,List.mem_append] at staged
      rcases staged with supplied | vacant
      · rcases a.target.2.2.1 with empty | ⟨_,_,_,active⟩
        · simp [empty] at supplied
        have live := active i supplied
        cases found : a.body.image.proc.decl.args[i]? with
        | none => simp [found] at live
        | some s =>
          simp [found] at live
          exact received body found live.1.2 live.2
      simp at vacant
      obtain ⟨j,below,rfl⟩ := vacant
      obtain ⟨slot,hit,_,ty,live⟩ := (signature a.target.1).output j below
      exact received body hit ty live
  have same : ∀ i v, i ∈ targets a.header b → i ∈ a.header.captures → h.inputs[i]? = some (.word v) → field raw i = v := by
    intro i v live captured input
    have valid := a.snapshots
    simp only [Compiler.Rendered.Views.snapshots,Bool.or_eq_true,Bool.and_eq_true] at valid
    rcases valid with empty | ⟨⟨direct,plain⟩,all_⟩
    · simp [List.isEmpty_iff.mp empty] at captured
    have kept := Captured.captured a.body.image.resolved plain direct (List.all_eq_true.mp all_ _ captured) ran
    obtain ⟨below,word⟩ := List.getElem?_eq_some_iff.mp input
    have got := (ready i live).2
    rw [C.Views.readWord,kept,C.Views.initial,Array.getElem?_append_left (by simp [Caller.actuals]; omega)] at got
    simp [C.Views.inherit,Caller.actuals,List.getElem?_append_left,below,word,C.Views.Value.inherit] at got
    exact got.symm
  have fields : (targets a.header b).mapM (C.Views.readWord c) = some (words a.header b raw) :=
    mapValues (fun i hi => (ready i hi).2)
  have effects : Interleaving.Confined (writable a.header.ranges h) m final := by
    apply changes.weaken
    intro r i hit
    obtain ⟨k,mem,bounds⟩ := writes_of a.arguments ok.args hit
    exact ⟨k,subset a mem,bounds⟩
  have obj := ok.words.after effects
  have sep := separate ok.good.2 a.pointers obj
  have within : positions (words a.header b raw).length ⊆ positions a.header.ranges.outputs.length := by
    intro k member
    obtain ⟨index,lane⟩ := position_iff.mp member
    exact position_iff.mpr ⟨Nat.lt_of_lt_of_le index (capacity a.header b raw),lane⟩
  obtain ⟨out,store,written⟩ := publication (values := words a.header b raw)
    (fun k m => obj k (within m)) (fun k m j n => sep k (within m) j (within n))
  exact ⟨.flag b,out,by simp [finish,fields,store,C.Scalar.StatusTest.boolean],
    .completed same (fun i hi => (ready i hi).1) effects store written⟩

variable (ok : Supplied a.header h m)
include rt ok

theorem returns (done : Completed source a.body.original policy (h.logical a.header.call.outputs.length) m obs final) :
    ∃ fuel reply heap, run a.product clang header macros fuel h m.regions = .returned reply heap ∧
      Effect a.header h m obs final reply heap := by
  obtain ⟨fuel,b,slots,ran,body,changes⟩ := a.body.source_to_c (entry a ok) done
  obtain ⟨reply,heap,end_,effect⟩ := exposure a ok body ran changes
  exact ⟨fuel,reply,heap,by rw [entered a rt macros ok,ran]; exact end_,effect⟩

theorem source_iff (policy : RunPolicy) :
    (∃ fuel, run a.product clang header macros fuel h m.regions = .returned reply heap) ↔
    ∃ seen after, Completed source a.body.original policy (h.logical a.header.call.outputs.length) m seen after ∧
      Effect a.header h m seen after reply heap := by
  constructor
  · rintro ⟨fuel,ret⟩
    rw [entered a rt macros ok] at ret
    cases ran : C.Views.Program.invoke a.product.unit.definitions a.header.call.target fuel (h.actuals a.header.call.outputs.length) m.regions <;>
      rw [ran] at ret <;> try contradiction
    obtain ⟨obs,final,src,rfl,body,changes⟩ := a.body.c_to_source (entry a ok) policy ran
    obtain ⟨out,after,end_,effect⟩ := exposure a ok body ran changes
    cases end_.symm.trans ret
    exact ⟨obs,final,src,effect⟩
  · rintro ⟨seen,after,done,effect⟩
    obtain ⟨fuel,_,_,ran,got⟩ := returns a rt macros ok done
    cases effect
    rename_i _ _ store _
    cases got
    rename_i _ _ got _
    cases Option.some.inj (store.symm.trans got)
    exact ⟨fuel,ran⟩

theorem defined (fuel : Nat) : run a.product clang header macros fuel h m.regions ≠ .undefined := by
  let policy : RunPolicy := {}
  rw [entered a rt macros ok]
  cases ran : C.Views.Program.invoke a.product.unit.definitions a.header.call.target fuel (h.actuals a.header.call.outputs.length) m.regions with
  | running _ => simp [finish]
  | undefined => exact (a.body.defined (entry a ok) policy fuel ran).elim
  | returned _ _ _ =>
    obtain ⟨_,_,_,rfl,body,changes⟩ := a.body.c_to_source (entry a ok) policy ran
    obtain ⟨_,_,done,_⟩ := exposure a ok body ran changes
    rw [done]
    simp

end Worker

open Compiler.Rendered.Views

/-- Select the active header and, for a conditional export, the
    corresponding worker before checking or capturing caller words. -/
def linked (raw : C.Export) (configured : Bool) (env : C.Views.Runtime.Environment)
    (header : String) (macros : C.Scalar.Helpers) (fuel : Nat) (h : Caller) (heap : Heap) : ABI.Result :=
  match C.Views.Runtime.active? env h.bigEndian header with
  | none => .undefined
  | some contents =>
    match if configured then Profile.active env.settings contents.source.macros raw else some raw with
    | none => .undefined
    | some product => run product env.clang header macros fuel h heap contents.host

variable {source : Checked} {root sym header : String} {output : Core.Result C.Export} {profile : Option Bool}
variable {raw : C.Export} {env : C.Views.Runtime.Environment} {h : Caller} {m : Memory} {reply : Reply} {heap : Heap}
variable (a : Editor source root sym (Profile.output profile output))
variable (contents : C.Views.Runtime.Active env h.bigEndian header)
variable (speed : ∀ fast ∈ profile, C.Preprocessor.Speed.enabled contents.source.macros = fast)
variable (issued : output = .ok raw)
include contents speed issued

theorem linked_eq (macros fuel data) :
    linked raw profile.isSome env header macros fuel h data = run a.product env.clang header macros fuel h data := by
  have found : (if profile.isSome then Profile.active env.settings contents.source.macros raw
      else some raw) = some a.product := by
    cases profile with
    | none => exact congrArg some (Except.ok.inj (issued.symm.trans a.generated))
    | some fast =>
      obtain ⟨_,made,found⟩ := Profile.origin a.generated
      cases Except.ok.inj (made.symm.trans issued)
      rw [Profile.linked,speed fast rfl,found]
      rfl
  simp only [linked,Packed.selected contents,found]
  exact host a.product env.clang header macros fuel h data contents.host

theorem linked_source_iff (rt : C.Views.Runtime.Checked env.clang header) (macros : C.Scalar.Helpers)
    (ok : Supplied a.header h m) (policy : RunPolicy) :
    (∃ fuel, linked raw profile.isSome env header macros fuel h m.regions = .returned reply heap) ↔
    ∃ seen after, Completed source a.body.original policy (h.logical a.header.call.outputs.length) m seen after ∧
      Effect a.header h m seen after reply heap := by
  simp only [linked_eq a contents speed issued]
  exact source_iff a rt macros ok policy

end ViveProofs.Renderer.Views.ABI.Edits
