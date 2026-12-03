-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption.Source

/-!
# Physical explanation of an interruption

A descent saves the actual caller with its transferred operands
removed. The prepared call and suspended stack determine which
values are still held if an opaque worker faults. The explanation
keeps their original frames in innermost-first order.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption

open Core Reference Marked
open Paths (Location Focus Event Walk Active Move)
open Provider (Incident Blocked Interrupted Interrupts)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

abbrev Stack := List Machine.Continuation

def suspended (a : Location σ) (e : Event σ) : Stack :=
  match e with
  | .enter .. =>
    match a.proc.code[a.pc]? with
    | some (.step (.call _ _ args ws) y z) =>
      match prepareCall a.slots args ws with
      | .ok (some (_,parents)) => [Provider.save a.frame args parents y z]
      | _ => []
    | _ => []
  | .reply .. => []

@[simp] theorem suspended_enter {a : Location σ} (site : a.proc.code[a.pc]? = some (.step (.call target ty args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents))) :
    suspended a (.enter target xs) = [Provider.save a.frame args parents y z] := by
  simp [suspended,site,prep]

inductive At (p : Program) (ctx : Session g σ) (a : Location σ) : Origin σ → Stack → Prop where
  | worker (fetch : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
      (prep : prepareCall a.slots args ws = .ok (some (xs,parents)))
      (found : Machine.findProc g name = .ok q) (local_ : q.decl.nativeLeaf.isSome = false)
      (outside : p.definition name = none)
      (issue : Interrupted g ctx.policy ctx.oracle (Machine.frame q xs) [] a.mem a.host cause n k) :
      At p ctx a ⟨a.expose p,.procedure name,xs,cause,n,k⟩ [Provider.save a.frame args parents y z]
  | native (fetch : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
      (prep : prepareCall a.slots args ws = .ok (some (xs,parents)))
      (found : Machine.findProc g name = .ok q) (leaf : q.decl.nativeLeaf = some fn)
      (outside : p.definition name = none) (none_ : ∀ out k, ¬ ctx.oracle fn xs a.mem a.host out k) :
      At p ctx a ⟨a.expose p,.procedure name,xs,.blocked,a.mem,a.host⟩ []
  | item (fetch : a.proc.code[a.pc]? = some (.step (.exchange x (.lit i) y) yes no)) (diff : x ≠ y)
      (invalid : Exchange.replace i a.slots[x]! a.slots[y]! = none) :
      At p ctx a ⟨a.expose p,.item i,#[a.slots[x]!,a.slots[y]!],.blocked,a.mem,a.host⟩ []
  | text (fetch : a.proc.code[a.pc]? = some (.step (.host (.textEq x y)) yes no))
      (invalid : equalText a.mem a.slots[x]! a.slots[y]! = none) :
      At p ctx a ⟨a.expose p,.textEq,#[a.slots[x]!,a.slots[y]!],.blocked,a.mem,a.host⟩ []

inductive Explained (p : Program) (ctx : Session g σ) : Location σ → List (Event σ) → Origin σ → Stack → Prop where
  | here (issue : At p ctx a origin stack) : Explained p ctx a [] origin stack
  | quiet (move : Approach ctx.policy a.proc a.mem j t a.pc a.slots)
      (tail : Explained p ctx (a.advance j t) events origin stack) : Explained p ctx a events origin stack
  | go (move : Paths.Action ctx a e b) (vis : e.visible p) (tail : Explained p ctx b events origin stack) :
      Explained p ctx a (e.expose p :: events) origin (stack ++ suspended a e)

def Occurs (p : Program) (ctx : Session g σ) (a : Location σ) (events : List (Event σ)) (origin : Origin σ) :=
  ∃ stack, Explained p ctx a events origin stack

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
