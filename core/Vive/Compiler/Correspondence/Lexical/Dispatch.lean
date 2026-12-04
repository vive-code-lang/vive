-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Wiring
import Vive.Compiler.Correspondence.Lexical.Writeback
import Vive.Compiler.Correspondence.Lexical.Follows

/-! A pending request identifies the selected target and the exact
    physical arguments. The admissible replies establish different
    continuation conditions. They permit arbitrary changes to memory
    and provider state admitted by the request's interpretation. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Region.Reference (World Invoked Local activation)

def Site.pack (q : CheckedProc) (slot : Slots) (x : World σ) (site : Site) : Region.Reference.State σ :=
  (site.target q slot x.1,x.2)

@[simp] theorem Site.zero (site : Site) :
    Region.Reference.depth (site.target q slots m) = 0 := by cases site <;> rfl

structure Dispatch (w : Worker) (pc : Nat) (s : State) (name : Request) (terms : List Term) where
  inputs : List Nat
  outputs : List Nat
  yes : Nat
  no : Nat
  profile : Profile
  imported : w.imports name = some profile
  places : inputs.length = profile.arity
  width : outputs.length = profile.width
  tags : profile.encoding.tagged profile.result
  windows : List CallWindow
  scope : Windows.shapes windows inputs.length
  once : outputs.Nodup
  site : ∃ types, w.proc.code[pc]? = some (.step (.call profile.symbol types (inputs++outputs) windows) yes no)
  gathers : givenAt s profile.params name windows inputs terms
  domains : ∀ {v ctx xs}, s.facts.holds v → profile.params.provide ctx name (Terms.eval v terms) = some xs → profile.accepts xs
  fresh : ∀ {v slots width}, s.Valid v slots width → vacant slots outputs

namespace Dispatch

variable {w : Worker} {s : State}

def read (w : Worker) (pc : Nat) (s : State) (name : Request) (terms : List Term) :
    Result (Dispatch w pc s name terms) := do
  match h : w.proc.code[pc]? with
  | some (.step (.call n types args windows) yes no) =>
    match imp : w.imports name with
    | none => throw s!"no interpretation for '{name}'"
    | some profile =>
      let inputs := args.take profile.arity
      let outputs := args.drop profile.arity
      if ok : profile.symbol = n ∧ inputs.length = profile.arity ∧
          outputs.length = profile.width ∧ profile.encoding.tagged profile.result ∧ outputs.Nodup then
        let check : Result (PLift (Windows.shapes windows inputs.length)) :=
          if h : Windows.shapes windows inputs.length then .ok ⟨h⟩ else .error "invalid projection layout"
        let scope ← check
        let prep ← s.preflight profile.params name windows inputs terms
        let bounds ← Borrowed.validateInput s.facts profile.requires profile.params name terms
        let fresh ← checkVacant s outputs
        return ⟨inputs,outputs,yes,no,profile,imp,ok.2.1,ok.2.2.1,ok.2.2.2.1,windows,scope.down,ok.2.2.2.2,
          ⟨types,by simpa [inputs,outputs,ok.1] using h⟩,prep.down,bounds.down,fresh.down⟩
      throw s!"expected '{name}' ({profile.arity} inputs), found '{n}' ({inputs.length} inputs)"
  | _ => throw s!"expected a value call at PC {pc}"

variable (d : Dispatch w pc s name terms)

def carried (r : Option Row) (i : Nat) :=
  let args := d.inputs ++ d.outputs
  let index := args.idxOf i
  if i < w.proc.decl.slots.length ∧ args.Nodup ∧ i ∈ args ∧ index < d.inputs.length ∧ Windows.plain d.windows index then
    d.profile.encoding.position (d.profile.encoding.status r) d.inputs.length index
  else none

def next (r : Option Row) :=
  Node.here (if d.profile.encoding.status r then d.yes else d.no) (s.reply d.inputs d.outputs r d.profile.encoding (d.carried r))

def modes := (d.profile.encoding.options d.profile.result).filter (fun r => d.profile.exits (d.profile.encoding.status r))

def outcome (v : Valuation) (value : Option Packet) (x : World σ) (y : Region.Reference.State σ) :=
  ∃ r ∈ d.modes, fitsReply r value ∧ ∃ slots,
    (d.next r).state.Valid (v.next value) slots w.proc.decl.slots.length ∧ y = (d.next r).site.pack w.proc slots x

theorem outcome_of_published (seen : s.Valid v slots w.proc.decl.slots.length)
    (wires_ : Windows.Chain slots d.windows 0 d.inputs args)
    (prep : prepareCall slots (d.inputs++d.outputs) d.windows = .ok (some (Borrowed.callArgs args count,parents)))
    (lends : Borrowed.returned args returned)
    (can : d.profile.exits (d.profile.encoding.flag value)) (got : d.profile.encoding.present d.profile.arity d.profile.result value returned) :
    d.outcome v value x (Region.Reference.answerTo
      (Region.Reference.saved ⟨w.proc,pc,slots⟩ (d.inputs++d.outputs) parents d.yes d.no)
      (.returned (d.profile.encoding.flag value) returned) x) := by
  obtain ⟨r,hit,mode,flag⟩ := Encoding.reply got d.tags
  have out : d.profile.encoding.exposed d.inputs.length d.outputs.length value returned := by rw [d.places,d.width]; exact got.1
  have stays := keptViews.writeback (wires_.restored prep lends) (d.fresh seen)
  have passed {i j} (picked : d.carried r i = some j) :
      Encoding.restored (some j) (value.getD []) (writeback slots d.inputs d.outputs (restoreParents parents returned))[i]? := by
    unfold carried at picked; dsimp at picked; split at picked
    · rename_i ok
      let inputs := d.inputs ++ d.outputs
      let k := inputs.idxOf i
      obtain ⟨inside,distinct,used,index,plain⟩ := ok
      rw [flag] at picked
      obtain ⟨x,lane,present⟩ := Encoding.carried out index picked
      have got : (restoreParents parents returned)[k]? = some (some (.word x)) := by
        rw [restoreParents_other parents returned (prepare_plain prep plain).2]; exact present
      have room : i < (moveArgs slots inputs).size := by rw [moveArgs_size,seen.size]; exact inside
      have placed := Lexical.restored (ins := []) (outs := inputs) (returned := restoreParents parents returned) room distinct used
      simp only [List.nil_append,List.length_nil,Nat.zero_add] at placed
      change (writeback slots d.inputs d.outputs (restoreParents parents returned))[i]? = some ((restoreParents parents returned)[k]!) at placed
      exact ⟨x,lane,by simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,got] using placed⟩
    · cases picked
  have h := seen.reply (d.fresh seen) d.once stays d.profile.encoding (r := r) (value := value) (fun j size => by
    rw [flag,restoreParents_other parents returned (prepare_plain prep (d.scope.plain (by omega))).2]
    exact Encoding.cell out size) passed mode
  refine ⟨r,List.mem_filter.mpr ⟨hit,by simpa [flag] using can⟩,mode,_,h,?_⟩
  rw [next,flag]; rfl

theorem issue (a : Agreement w.imports p policy oracle calls meaning (Valuation.roots v) probe) (seen : s.Valid v slots w.proc.decl.slots.length)
    (rest : ∀ {out x y}, d.outcome v out x y → Follows (activation p policy oracle calls) meaning (w.imports.Allows (Valuation.roots v)) probe.focus (k out) x y post (cost-1)) :
    Follows (activation p policy oracle calls) meaning (w.imports.Allows (Valuation.roots v)) probe.focus (.ask name (terms.map (Term.eval v)) k)
      world ((Site.here pc).pack w.proc slots world) post cost := by
  obtain ⟨ty,site⟩ := d.site
  let f := Machine.Frame.mk w.proc pc slots
  have at_ : f.proc.code[f.pc]? = some (.step (.call d.profile.symbol ty (d.inputs++d.outputs) d.windows) d.yes d.no) := site
  obtain ⟨_,_,given,same,wired⟩ := d.gathers seen
  have eligible := Borrowed.admitted.transport (d.domains seen.facts given) same
  obtain ⟨parents,prep⟩ := wired.prepared d.scope (d.fresh seen)
  rw [d.width] at prep

  have signal := (a.signals.call (a := world) d.imported given same eligible).trans (SmallStep.raised_here at_ prep).symm
  refine Follows.ask (P := d.outcome v) (k := k) signal (.call d.imported given (d.domains seen.facts given)) (fun h => h) ?_ ?_ rest
  · intro x state r
    obtain ⟨s,ran,out,lends⟩ := a.produce d.imported given same eligible r
    exact ⟨_,ran.step at_ prep,d.outcome_of_published seen wired prep lends (a.exits d.imported ran) out⟩
  · intro tr y step
    obtain ⟨rfl,stop,state,observed,rfl⟩ := Region.Reference.invoked at_ prep step
    obtain ⟨val,ret,called,rfl,output,lends⟩ := a.observe d.imported given same eligible observed
    exact ⟨rfl,val,state,called,d.outcome_of_published seen wired prep lends (a.exits d.imported observed) output⟩

end Dispatch

end Vive.Compiler.Correspondence.Lexical
