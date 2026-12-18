-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Compaction.Elision
import Vive.C.Compaction.Layout

/-! Relate the parsed branch and typed transfer to the Reference effect
at the corresponding program counter. -/
namespace Vive.Compiler.Optimization.Compaction
open Core Core.Native Core.Reference C.Compaction
variable {q : Request} {site : Site} {b : Block} {e : Emitter}

private theorem accepted (move : q.kind.move arg ty copy skip = some m)
    (read : q.inputs s = .ok (cap,call)) : m.accepts call := by
  obtain ⟨kind,i,j⟩ := q
  cases kind with
  | start a =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp move
    obtain ⟨⟨_,_⟩,_,tail⟩ := Result.bind_ok read
    obtain ⟨_,_,done⟩ := Result.bind_ok tail
    cases done
    rfl
  | keep =>
    cases move
    obtain ⟨⟨_,_⟩,_,tail⟩ := Result.bind_ok read
    obtain ⟨_,_,done⟩ := Result.bind_ok tail
    cases done
    rfl
  | stop | next | nextBack | last =>
    cases move
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok read
    cases done
    rfl

structure Operands (e : Emitter) (pc : Nat) (q : Request) (t : Transfer) : Prop where
  item : C.Scalar.Parser.parsePlace (e.place q.item) = some t.item
  typed : ∃ decl elem, e.proc.decl.slots[q.cursor]? = some decl ∧
    (if q.kind matches .last then decl.ty.referent else decl.ty) = .compact elem ∧
    C.Scalar.Parser.parsePlace (e.storagePlace q.cursor decl.ty) = some t.cursor ∧
    q.kind.move (position e) (e.layout.ctype elem) (e.layout.hostBinding elem).isSome (q.skips e.toProcedure pc) = some t.move

theorem operands (h : site.expected e pc = some b) : Operands e pc site.request b.toTransfer ∧
    b.yes = C.label site.yes ∧ b.no = (if site.request.skips e.toProcedure pc then none else some (C.label site.no)) := by
  unfold Site.expected at h
  obtain ⟨s,slot,tail⟩ := Option.bind_eq_some.mp h
  split at tail <;> try contradiction
  rename_i elem type_
  obtain ⟨_,move,tail⟩ := Option.bind_eq_some.mp tail
  obtain ⟨_,cur,tail⟩ := Option.bind_eq_some.mp tail
  obtain ⟨_,item,done⟩ := Option.bind_eq_some.mp tail
  cases done
  exact ⟨⟨item,s,elem,slot,type_,cur,move⟩,rfl,rfl⟩

private theorem succeeds {call : LogicalCall α} (safe : call.elidable) : call.apply.success := by
  cases call <;> try contradiction
  case start b n =>
    change n ≤ b.size at safe
    simp [LogicalCall.apply,safe,Reply.success]
  case stop c =>
    change c.unread = [] at safe
    simp [LogicalCall.apply,Core.Compaction.close,safe,Reply.success]
  case next c =>
    obtain ⟨⟨x,d⟩,hit⟩ := Option.isSome_iff_exists.mp safe
    simp [LogicalCall.apply,hit,Reply.success]
  case keep c x =>
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp safe
    simp [LogicalCall.apply,hit,Reply.success]

def Corresponds (site : Site) (b : Block) (slots : Slots) (mem : Memory) (policy : RunPolicy)
    (cap : Nat) (inp : NativeCall Value) (call : LogicalCall Value) : Prop :=
  ∃ reply, Matches cap reply call.apply ∧
    b.run inp = some (C.label (if reply.success then site.yes else site.no),reply) ∧
    runOp policy slots mem site.request.op = .ok (site.request.reply slots cap call.apply mem) ∧
    (reply.success → reply.base = some inp.base ∧ ∀ layout : C.Compaction.Layout, layout.Fits cap → inp.Sized layout cap)

theorem agreement (match_ : site.expected e pc = some b)
    (plan : Optimizer.CursorPlan p e.toProcedure)
    (reach : Reachable p policy root args initial e.proc pc s)
    (member : root ∈ p.procs) (arity : args.size = root.decl.args.length)
    (read : site.request.inputs s = .ok (cap,call)) (native : Arguments cap inp call) :
    Corresponds site b s mem policy cap inp call := by
  obtain ⟨maps,yes,no⟩ := operands match_
  obtain ⟨_,_,_,_,_,move⟩ := maps.typed
  have ok : b.move.accepts inp = true := native.accepts.trans (accepted move read)
  let skip := site.request.skips e.toProcedure pc
  have allowed : skip = true → call.elidable := Request.elidable plan reach member arity read
  have cond : b.no.isNone = skip := by rw [no]; cases h : site.request.skips e.toProcedure pc <;> simp [skip,h]
  obtain ⟨reply,run,same⟩ := native.step allowed
  refine ⟨reply,same,?_,Request.step read,fun pass =>
    ⟨same_base run pass,fun _ fit => native.sized (same.success ▸ pass) fit⟩⟩
  unfold Block.run
  simp only [ok,cond,run]
  cases resp : reply.success
  · have test : site.request.skips e.toProcedure pc = false := by
      cases h : site.request.skips e.toProcedure pc
      · rfl
      · have := same.success.trans (succeeds (allowed h))
        rw [resp] at this
        contradiction
    simp [no,test,resp,guard]
  · simp [yes,resp,guard]

end Vive.Compiler.Optimization.Compaction
