-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
  width : outputs.length = profile.result.width
  once : outputs.Nodup
  site : ∃ types, w.proc.code[pc]? = some (.step (.call profile.symbol types (inputs++outputs) []) yes no)
  gathers : givenAt s profile.params name inputs terms
  fresh : ∀ {v slots width}, s.Valid v slots width → vacant slots outputs

namespace Dispatch

variable {w : Worker} {s : State}

def read (w : Worker) (pc : Nat) (s : State) (name : Request) (terms : List Term) :
    Result (Dispatch w pc s name terms) := do
  match h : w.proc.code[pc]? with
  | some (.step (.call n types args []) yes no) =>
    match imp : w.imports name with
    | none => throw s!"no interpretation for '{name}'"
    | some profile =>
      let inputs := args.take profile.arity
      let outputs := args.drop profile.arity
      if ok : profile.symbol = n ∧ inputs.length = profile.arity ∧
          outputs.length = profile.result.width ∧ outputs.Nodup then
        let prep ← s.preflight profile.params name inputs terms
        let fresh ← checkVacant s outputs
        return ⟨inputs,outputs,yes,no,profile,imp,ok.2.1,ok.2.2.1,ok.2.2.2,
          ⟨types,by simpa [inputs,outputs,ok.1] using h⟩,prep.down,fresh.down⟩
      throw s!"expected '{name}' ({profile.arity} inputs), found '{n}' ({inputs.length} inputs)"
  | _ => throw s!"expected a value call at PC {pc}"

variable (d : Dispatch w pc s name terms)

def next (r : Option Row) :=
  Node.here (if r.isSome then d.yes else d.no) (s.reply d.inputs d.outputs r)

def outcome (v : Valuation) (value : Option Packet) (x : World σ) (y : Region.Reference.State σ) :=
  ∃ r ∈ d.profile.result.options, fitsReply r value ∧ ∃ slots,
    (d.next r).state.Valid (v.next value) slots w.proc.decl.slots.length ∧ y = (d.next r).site.pack w.proc slots x

theorem outcome_of_published (seen : s.Valid v slots w.proc.decl.slots.length)
    (wires_ : gather slots d.inputs = wires args) (lends : Borrowed.returned args returned)
    (got : published d.profile.arity d.profile.result value returned) :
    d.outcome v value x (Region.Reference.answerTo
      (Region.Reference.saved ⟨w.proc,pc,slots⟩ (d.inputs++d.outputs) [] d.yes d.no)
      (.returned value.isSome returned) x) := by
  obtain ⟨r,hit,mode⟩ := got.reply
  have out : emitted d.inputs.length d.outputs.length value returned := by rw [d.places,d.width]; exact got.1
  have stays := keptViews.writeback wires_ (d.fresh seen) lends
  have h := seen.reply (d.fresh seen) d.once stays out mode
  refine ⟨r,hit,mode,_,h,?_⟩
  rw [next,mode.flag]; rfl

theorem issue (a : Agreement w.imports p policy oracle calls meaning (Valuation.roots v)) (seen : s.Valid v slots w.proc.decl.slots.length)
    (rest : ∀ {out x y}, d.outcome v out x y → Follows (activation p policy oracle calls) meaning (k out) x y post (cost-1)) :
    Follows (activation p policy oracle calls) meaning (.ask name (terms.map (Term.eval v)) k)
      world ((Site.here pc).pack w.proc slots world) post cost := by
  obtain ⟨ty,site⟩ := d.site
  let f := Machine.Frame.mk w.proc pc slots
  have at_ : f.proc.code[f.pc]? = some (.step (.call d.profile.symbol ty (d.inputs++d.outputs) []) d.yes d.no) := site
  obtain ⟨_,given,wired⟩ := d.gathers seen
  have prep := preflight wired (d.fresh seen)
  rw [d.width] at prep

  refine Follows.ask (P := d.outcome v) (k := k) (fun h => h) ?_ ?_ rest
  · intro x state r
    obtain ⟨s,ran,out,lends⟩ := a.produce d.imported given r
    exact ⟨_,ran.step at_ prep,d.outcome_of_published seen wired lends out⟩
  · intro tr y step
    obtain ⟨rfl,stop,state,observed,rfl⟩ := Region.Reference.invoked at_ prep step
    obtain ⟨val,ret,called,rfl,output,lends⟩ := a.observe d.imported given observed
    exact ⟨rfl,val,state,called,d.outcome_of_published seen wired lends output⟩

end Dispatch

end Vive.Compiler.Correspondence.Lexical
