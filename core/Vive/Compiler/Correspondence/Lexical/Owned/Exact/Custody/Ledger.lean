-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
import Vive.Core.Reference.Typing.Ownership.Accounting

/-!
# Resource custody at a pending lexical call

For each owner identity, host handle or unit of capacity the
caller starts with its argument holdings. The change in the
allocator and receipt logs gives the net contribution of all
earlier actions. Subtracting what went to the next invocation
gives the caller’s remaining custody. This uses only lexical
inputs, public responses and memory at each handoff.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody

open Core Reference
open Paths (Location Focus Event)
open Interruption (Stack Origin Pending)
open Reference.Ownership (Asset)
open Destruction (Inventory)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

abbrev Stock := Asset → Nat

noncomputable def reserved (entry : Focus σ) (call : Pending σ) : Stock :=
  fun a => (a.frame entry.args + a.released entry.mem + a.held call.caller.mem) -
    (a.frame call.actual + a.released call.caller.mem + a.held entry.mem)

noncomputable def reserves (entry here : Focus σ) (origin : Origin σ) : List (Event σ) → List Stock
  | [] => [reserved entry ⟨here,origin.target,origin.actual⟩]
  | .reply reply _ n k :: tail => reserves entry (here.received reply n k) origin tail
  | .enter name xs :: tail =>
    let child := Focus.start name xs here.mem here.host
    reserves child child origin tail ++ [reserved entry ⟨here,.procedure name,xs⟩]

noncomputable def stock (k : Machine.Continuation) : Stock := fun a => a.frame k.caller.slots

def Reached (ctx : Session g σ) := Provider.Prefix g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host

def Started (ctx : Session g σ) (entry : Focus σ) (ks : Stack) :=
  ∃ q, Reached ctx (Machine.frame q entry.args) ks entry.mem entry.host

structure Situated (ctx : Session g σ) (entry : Focus σ) (a : Location σ) (ks : Stack) : Prop where
  start : Started ctx entry ks
  now : Reached ctx a.frame ks a.mem a.host

theorem begin (ctx : Session g σ) : Situated ctx (Interruption.Input ctx) (Location.initial ctx) [] :=
  ⟨⟨ctx.proc,.begin⟩,.begin⟩

structure Funding (ctx : Session g σ) : Prop where
  frames : Typed.Accounting.NoPools g ctx.root ctx.notes
  pays : Typed.Accounting.Pays g ctx.oracle
  funds : Asset.capacity.frame ctx.args ≤ ctx.mem.held

theorem Funding.balance (credit : Funding ctx) (seen : Reached ctx f stack mem state) :
    Reference.Ownership.Balance (fun a => a.frame ctx.args) ctx.mem (Reference.Ownership.assets f stack) mem := by
  let a := ctx.available
  have law : Typed.Accounting.Program g ctx.root ctx.notes :=
    ⟨ctx.typed,a.2.1.dispatch ctx.typed ctx.concrete,ctx.concrete,a.2.2.1,a.2.2.2.1,credit.frames⟩
  have mono := a.1 ctx.proc (List.mem_of_find?_eq_some (Checked.findProc?_eq .. ▸ ctx.selected))
  exact (law.prefix_ credit.pays ctx.selected mono ctx.inputs credit.funds seen).1

theorem reserved_data (credit : Funding ctx) (entry_ : Started ctx entry ks)
    (next : Reached ctx (Machine.frame q pending.actual) (saved :: ks) pending.caller.mem pending.caller.host) :
    reserved entry pending = stock saved := by
  funext a
  obtain ⟨_,start_⟩ := entry_
  have before := (credit.balance start_).2 a
  have after := (credit.balance next).2 a
  simp only [Reference.Ownership.assets,Machine.frame,Asset.entry,weight.cons] at before after
  unfold reserved stock
  omega

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody
