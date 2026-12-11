-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Launch
import Vive.Compiler.Service.Profiles
import Vive.Core.Reference.Policy.Frame

/-! For the public service policy, one finite configuration query
determines the exact result of the next active instruction. -/
namespace Vive.Compiler.Service.Launch
open Vive.Core Reference
open Scheduler (Activation World)
open Vive.Runtime.Service (RunOptions)
open Vive.Std (Operation)

inductive Query where
  | fixed
  | branch
  | allocator
  | bank (key : Key)
  | channel
  | transaction
  /-- May block without consulting a launch option. -/
  | publication
  deriving DecidableEq, Inhabited

def restrict (q : Query) (c : RunOptions) : RunOptions :=
  match q with
  | .fixed | .publication => {}
  | .branch => {branch := c.branch}
  | .allocator => {allocation := c.allocation}
  | .bank key => {allocation := c.allocation, deny := if c.deny = some key then some key else none}
  | .channel => {channelIO := c.channelIO}
  | .transaction => {cancel := c.cancel, deliver := c.deliver, ack := c.ack}

private instance : Inhabited Vive.System.Row := ⟨Vive.System.Row.empty 0⟩

def Query.tests : Query → List Test
  | .fixed | .publication => []
  | .branch => [.flag .branch]
  | .allocator => [.flag .allocation]
  | .bank key => [.flag .allocation,.deny key]
  | .channel => [.flag .channelIO]
  | .transaction => [.flag .cancel,.flag .deliver,.flag .ack]

theorem Query.answer {s : Domain} {q : Query} (ok : Ready s q.tests) (seen : s.has cfg) :
    restrict q cfg = restrict q s.value := by
  have bit (f) (ask : Test.flag f ∈ q.tests) : f.read cfg = f.read s.value := ok _ ask cfg seen
  cases q
  case fixed | publication => rfl
  · have h : cfg.branch = s.value.branch := bit .branch (.head _)
    simp only [restrict,h]
  · have h : cfg.allocation = s.value.allocation := bit .allocation (.head _)
    simp only [restrict,h]
  · rename_i key
    have h : cfg.allocation = s.value.allocation := bit .allocation (.head _)
    have same : (cfg.deny == some key) = (s.value.deny == some key) := ok (.deny key) (.tail _ (.head _)) cfg seen
    have deny : (cfg.deny = some key) ↔ (s.value.deny = some key) := by simpa using Bool.eq_iff_iff.mp same
    simp only [restrict,h,deny]
  · have h : cfg.channelIO = s.value.channelIO := bit .channelIO (.head _)
    simp only [restrict,h]
  · have a : cfg.cancel = s.value.cancel := bit .cancel (.head _)
    have b : cfg.deliver = s.value.deliver := bit .deliver (.tail _ (.head _))
    have c : cfg.ack = s.value.ack := bit .ack (.tail _ (.tail _ (.head _)))
    simp only [restrict,a,b,c]

def protocol : Operation → Query
  | .channel _ | .sendWord .. | .recvWord .. => .channel
  | .publication _ => .publication
  | .transaction _ => .transaction

private def need : Policy.Question → Query
  | .request .. => .allocator
  | _ => .fixed

def preflight (a : Activation) (m : Memory) :=
  match Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! with
  | some (i,_,_) => Query.bank (a.banks[i]!.bank,a.banks[i]!.next)
  | none => need (Policy.question a.frame m)

def question (a : Activation) (m : Memory) : Query :=
  match a.frame.proc.code[a.frame.pc]! with
  | .step (.protocol cmd) .. => protocol cmd
  | .step (.bank _) .. | .step .choice .. => .branch
  | .step .joinStart .. => .fixed
  | _ => preflight a m

variable {c d : RunOptions} {a : Activation} {w : World}

private theorem readonly (h : restrict (need k) c = restrict (need k) d) :
    k.answer (policy c admitted) = k.answer (policy d admitted) := by
  cases k <;> try rfl
  have eq := congrArg RunOptions.allocation h
  change c.allocation = d.allocation at eq
  simp only [policy,eq]

private theorem sameDeny (h : restrict (.bank key) c = restrict (.bank key) d) :
    (c.deny == some key) = (d.deny == some key) := by
  have found := congrArg RunOptions.deny h
  apply Bool.eq_iff_iff.mpr
  by_cases x : c.deny = some key <;> by_cases y : d.deny = some key <;> simp [restrict,x,y] at found ⊢

private theorem frame (h : restrict (preflight a w.memory) c = restrict (preflight a w.memory) d) :
    Scheduler.advanceFrame p c (policy c admitted) a w = Scheduler.advanceFrame p d (policy d admitted) a w := by
  cases lookup : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! <;> simp only [preflight,lookup] at h
  · have next := Policy.advance (g := p) (stack := a.stack) (readonly (admitted := admitted) h)
    simp only [Scheduler.advanceFrame,lookup,next]
  · rename_i triple
    obtain ⟨i,_,_⟩ := triple
    have exact_ := congrArg RunOptions.allocation h
    change c.allocation = d.allocation at exact_
    have key := sameDeny h
    simp only [Scheduler.advanceFrame,policy,lookup,exact_,key]

private theorem hasBranch (h : restrict .branch c = restrict .branch d) : c.branch = d.branch := by
  have eq := congrArg RunOptions.branch h
  exact eq

private theorem command {op : Operation} (h : restrict (protocol op) c = restrict (protocol op) d) :
    Scheduler.runProtocol c a w op.model y n = Scheduler.runProtocol d a w op.model y n := by
  cases op <;> cases c <;> cases d <;> simp only [protocol,restrict,RunOptions.mk.injEq,true_and,and_true] at h
  all_goals try {rcases h with ⟨rfl,rfl,rfl⟩; rfl}
  all_goals subst_vars; try rfl

theorem active (h : restrict (question a w.memory) c = restrict (question a w.memory) d) :
    Scheduler.active p c (policy c admitted) a w = Scheduler.active p d (policy d admitted) a w := by
  generalize pc : a.frame.proc.code[a.frame.pc]! = ins
  simp only [question,pc] at h
  simp only [Scheduler.active,pc]
  cases ins <;> try exact frame h
  case step op _ _ =>
    cases op <;> try exact frame h
    case protocol => exact command h
    case bank => simp only [Scheduler.runBank,hasBranch h]
    case choice => rw [hasBranch h]
    case joinStart => rfl

end Vive.Compiler.Service.Launch
