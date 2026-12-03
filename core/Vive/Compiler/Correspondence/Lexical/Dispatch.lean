-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Writeback
import Vive.Compiler.Correspondence.Lexical.Follows

/-! A pending request identifies the selected target and the exact
    physical arguments. The two possible replies establish different
    continuation conditions. Both permit arbitrary changes to memory
    and provider state admitted by the request's interpretation. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Region.Reference (World Invoked Local activation)

def Site.pack (q : CheckedProc) (slot : Slots) (x : World σ) (site : Site) : Region.Reference.State σ :=
  (site.target q slot x.1,x.2)

@[simp] theorem Site.zero (site : Site) :
    Region.Reference.depth (site.target q slots m) = 0 := by cases site <;> rfl

structure Dispatch (w : Worker) (pc : Nat) (s : State) (name : String) (terms : List Term) where
  inputs : List Nat
  dst : Nat
  yes : Nat
  no : Nat
  profile : Profile
  imported : w.imports name = some profile
  length : terms.length = profile.arity
  places : inputs.length = profile.arity
  site : ∃ types, w.proc.code[pc]? = some (.step (.call profile.symbol types (inputs++[dst]) []) yes no)
  gathers : s.gathers inputs terms
  vacant : ∀ {v slots width}, s.Valid v slots width → slots[dst]? = some none

namespace Dispatch

variable {w : Worker} {s : State}

def read (w : Worker) (pc : Nat) (s : State) (name : String) (terms : List Term) :
    Result (Dispatch w pc s name terms) := do
  match h : w.proc.code[pc]? with
  | some (.step (.call n types args []) yes no) =>
    match imp : w.imports name with
    | none => throw s!"no interpretation for '{name}'"
    | some profile =>
      let some dst := args.getLast? | throw "missing result place"
      let inputs := args.dropLast
      if ok : profile.symbol = n ∧ terms.length = profile.arity ∧ inputs.length = profile.arity ∧
          inputs ++ [dst] = args then
        let prep ← s.preflight inputs terms
        let fresh ← vacancy s dst
        return ⟨inputs,dst,yes,no,profile,imp,ok.2.1,ok.2.2.1,
          ⟨types,by rwa [ok.1,ok.2.2.2]⟩,prep.down,fresh.down⟩
      throw s!"expected '{name}' ({profile.arity} inputs), found '{n}' ({inputs.length} inputs)"
  | _ => throw s!"expected a scalar call at PC {pc}"

variable (d : Dispatch w pc s name terms)

def next (ok : Bool) := Node.here (if ok then d.yes else d.no) (s.reply d.inputs d.dst d.profile.result ok)

def outcome (v : Inputs) (value : Option UInt64) (x : World σ) (y : Region.Reference.State σ) :=
  let dest := d.next value.isSome
  ∃ slots, dest.state.Valid (v.next value) slots w.proc.decl.slots.length ∧ y = dest.site.pack w.proc slots x

theorem outcome_of_produced (seen : s.Valid v slots w.proc.decl.slots.length)
    (got : produced d.profile.arity d.profile.result value returned) :
    d.outcome v value x (Region.Reference.answerTo
      (Region.Reference.saved ⟨w.proc,pc,slots⟩ (d.inputs++[d.dst]) [] d.yes d.no)
      (.returned value.isSome returned) x) := by
  have h := seen.reply (Array.getElem?_eq_some_iff.mp (d.vacant seen)).1 (d.places.symm ▸ got)
  exact ⟨_,h,rfl⟩

theorem issue (a : Agreement w.imports p policy oracle calls meaning) (seen : s.Valid v slots w.proc.decl.slots.length)
    (rest : ∀ {out x y}, d.outcome v out x y → Follows (activation p policy oracle calls) meaning (k out) x y post (cost-1)) :
    Follows (activation p policy oracle calls) meaning (.ask name (terms.map (Term.eval v)) k)
      world ((Site.here pc).pack w.proc slots world) post cost := by
  obtain ⟨ty,site⟩ := d.site
  let f := Machine.Frame.mk w.proc pc slots
  have at_ : f.proc.code[f.pc]? = some (.step (.call d.profile.symbol ty (d.inputs++[d.dst]) []) d.yes d.no) := site
  have prep := preflight (d.gathers seen) (d.vacant seen)
  have arity : (terms.map (Term.eval v)).length = d.profile.arity := by simpa using d.length
  refine Follows.ask (P := d.outcome v) (k := k) (fun h => h) ?_ ?_ rest
  · intro x state r
    obtain ⟨s,ran,out⟩ := a.produce d.imported arity r
    exact ⟨_,ran.step at_ prep,d.outcome_of_produced seen out⟩
  · intro tr y step
    obtain ⟨rfl,stop,state,observed,rfl⟩ := Region.Reference.invoked at_ prep step
    obtain ⟨val,ret,called,rfl,output⟩ := a.observe d.imported arity observed
    exact ⟨rfl,val,state,called,d.outcome_of_produced seen output⟩

end Dispatch

end Vive.Compiler.Correspondence.Lexical
