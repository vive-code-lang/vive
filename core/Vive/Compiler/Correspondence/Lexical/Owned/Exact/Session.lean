-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Representation
import Vive.Core.Reference.Typing.Readiness

/-! The supplied initial frame and native responses determine a typed
execution context. At any reached prefix, including a nested worker,
the typing supplies the instruction and its physical operands. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference
open FrameOccupancy.Composition (Inputs)

structure Session (p : Checked) (σ : Type) where
  policy : RunPolicy
  oracle : Provider.Oracle σ
  root : String
  notes : Typing.Notes
  proc : CheckedProc
  selected : p.findProc? root = some proc
  available : Available p
  typed : Typing.WellTyped p root notes
  args : Slots
  inputs : Inputs p.records proc.decl args
  supplier : Provider.Supplies p oracle (Typed.Reply p.records)
  mem : Memory
  host : σ

namespace Session
variable {g : Checked} {ctx : Session g σ}

def Reached (ctx : Session g σ) (q : CheckedProc) (pc : Nat) (s : Slots) (m : Memory) (h : σ) :=
  ∃ stack, Provider.Prefix g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host ⟨q,pc,s⟩ stack m h

theorem begin (ctx : Session g σ) : ctx.Reached ctx.proc 0 (entrySlots ctx.proc ctx.args) ctx.mem ctx.host :=
  ⟨[],.begin⟩

theorem Reached.words (seen : ctx.Reached q pc s m h) : Words q s := by
  obtain ⟨_,path⟩ := seen
  exact ctx.available.words ctx.typed ctx.selected ctx.inputs ctx.supplier path

theorem concrete (ctx : Session g σ) : Typed.Instantiated g ctx.root ctx.notes :=
  ctx.available.1.instantiated ctx.typed

theorem Reached.active (seen : ctx.Reached q pc s m h) :
    ∃ input, Typed.Active g ctx.root ctx.notes ctx.policy q input pc s := by
  obtain ⟨_,path⟩ := seen
  exact Typed.prefix_typed ctx.typed (ctx.available.2.1.dispatch ctx.typed ctx.concrete)
    ctx.concrete ctx.available.2.2.1 ctx.available.2.2.2.1 (ctx.available.noFinish ctx.typed)
    ctx.selected ctx.inputs ctx.supplier path

theorem Reached.fetch (seen : ctx.Reached q pc s m h) : ∃ instr, q.code[pc]? = some instr := by
  obtain ⟨_,active⟩ := seen.active
  obtain ⟨_,_,instr,fetch,_⟩ := Typed.site ctx.typed active.position.reached
  exact ⟨instr,fetch⟩

theorem Reached.result (seen : ctx.Reached q pc s m h) (fetch : q.code[pc]? = some (.ret ok)) :
    Typed.Parameters g.records q.decl (q.decl.liveOnExit ok) s := by
  obtain ⟨_,active⟩ := seen.active
  obtain ⟨_,_,_,ins,_,local_,_⟩ := Typed.site ctx.typed active.position.reached
  cases Option.some.inj (ins.symm.trans fetch)
  cases local_ with
  | ret valid => exact active.physical.returned valid

theorem Reached.arguments (seen : ctx.Reached q pc s m h)
    (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (values,parents))) (lookup : Machine.findProc g name = .ok target) :
    Inputs g.records target.decl values := by
  obtain ⟨_,active⟩ := seen.active
  exact active.arguments ctx.typed ctx.concrete fetch prep (Provider.resolved lookup)

theorem Reached.runs (seen : ctx.Reached q pc s m h) (fetch : q.code[pc]? = some (.step op y z))
    (regular : Typed.direct op) (regions : Typed.TextRegions s m op) :
    ∃ effect, runOp ctx.policy s m op = .ok effect := by
  obtain ⟨_,active⟩ := seen.active
  have at_ := active.position.reached
  have sig := (ctx.typed.atProc q (Typing.reachable_typed ctx.typed at_).1).1.1
  obtain ⟨_,_,_,ins,_,local_,_⟩ := Typed.site ctx.typed at_
  cases Option.some.inj (ins.symm.trans fetch)
  cases local_ with
  | step types reads => exact (active.physical.retire _).runs ctx.available.2.2.1 sig types reads regular regions

end Session
end Vive.Compiler.Correspondence.Lexical.Owned.Exact
