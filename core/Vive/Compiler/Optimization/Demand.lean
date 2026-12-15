-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Local
import Vive.Compiler.Optimization.Flow
import Vive.Core.Reference.Provider.Call

/-! A completed execution witnesses ordinary reads, even if a provider
    earlier supplied an arbitrary frame. Follow the required reads in
    straight-line code up to the next comparison. -/
namespace Vive.Compiler.Optimization
open Core Reference Reference.Machine

inductive Capture where
  | word (slot : Nat)
  | borrow (slot : Nat) (path : PlacePath)

def Capture.slot : Capture → Nat
  | .word i | .borrow i _ => i

def Capture.op (c : Capture) (d : Nat) : Op :=
  match c with
  | .word i => .set d (.reg i)
  | .borrow i path => .borrow d i path

theorem Capture.ordinary (c : Capture) : ordinary (.step (c.op d) y n) := by
  cases c <;> rfl

def Capture.ready (c : Capture) (s : Slots) : Prop :=
  match c with
  | .word i => ∃ w, readArg s (.reg i) = .ok w
  | .borrow i path => ∃ v, readPlace s i path = .ok v

theorem Capture.same (c : Capture) (eq : liveAt s c.slot = liveAt t c.slot) :
    c.ready s ↔ c.ready t := by
  cases c <;> simp only [slot] at eq
  all_goals simp only [ready,readArg,readPlace,readRoot,eq]

theorem Capture.publish {c : Capture} (ready : c.ready s) :
    ∃ v, release v = id ∧ runOp policy s m (c.op d) = .ok ⟨true,s.set! d (some v),m⟩ := by
  cases c <;> obtain ⟨v,read⟩ := ready
  · exact ⟨.word v,by funext m; simp [release],by simp only [op,runOp,read,bind,Except.bind,pure,Except.pure]⟩
  · exact ⟨.reference v,by funext m; simp [release],by simp only [op,runOp,read,bind,Except.bind,pure,Except.pure]⟩

/-- Both outcomes of a byte load require its offset. A store also
    reads its payload. A select can skip either arm. -/
private def needed (c : Capture) (op : Op) : Bool :=
  match c with
  | .word i =>
    match op with
    | .set _ a | .countZeros _ _ a | .byteLoad _ _ a _ => a == .reg i
    | .cmp _ a b | .bin _ _ a b | .select _ _ a b .. | .byteStore _ a b _ =>
      a == .reg i || b == .reg i
    | _ => false
  | .borrow i path =>
    match op with
    | .borrow _ j p | .scalar _ (.project j p) => i == j && decide (path = p)
    | .len _ j | .slen _ j => i == j && decide (path = {})
    | _ => false

private theorem needed_ready (must : needed c op) (ran : runOp policy s mem op = .ok out) :
    c.ready s := by
  cases c with
  | word i =>
    cases op <;> simp only [needed,Bool.false_eq_true,Bool.or_eq_true,beq_iff_eq] at must
    all_goals
      first | (rcases must with rfl|rfl) | cases must
      all_goals
        simp only [runOp] at ran
        -- Follow the successful reads until the required operand.
        repeat' (obtain ⟨_,hit,ran⟩ := Result.bind_ok ran; try exact ⟨_,hit⟩)
  | borrow i path =>
    simp only [needed] at must
    split at must <;> try contradiction
    all_goals
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at must
      obtain ⟨rfl,rfl⟩ := must
      obtain ⟨_,first,_⟩ := Result.bind_ok ran
      first
      | exact ⟨_,first⟩
      | obtain ⟨v,read,_⟩ := Result.bind_ok first
        first | exact ⟨v,read⟩ | exact ⟨v,by rw [Loans.direct,read]⟩

private theorem next (site : f.proc.code[f.pc]? = some ins) (op : ordinary ins)
    (run : Provider.Execution p policy oracle f ks m host result mem final) :
    ∃ e, perform ins policy f.slots m = .ok e ∧
      Provider.Execution p policy oracle ⟨f.proc,e.pc,e.slots⟩ ks e.mem host result mem final := by
  cases run with
  | stop last =>
    cases last with
    | foreign call => cases call
    | ordinary raw =>
      rw [performed site op] at raw
      cases h : perform ins policy f.slots m <;> rw [h] at raw <;> cases raw
  | next first rest =>
    cases first with
    | foreign call =>
      cases call with
      | dispatch found _ _ _ _ =>
        cases site.symm.trans found
        contradiction
    | ordinary raw =>
      rw [performed site op] at raw
      cases h : perform ins policy f.slots m <;> rw [h] at raw <;> cases raw
      exact ⟨_,rfl,rest⟩

private theorem afterStep (ran : perform (.step op y n) policy slots mem = .ok after) :
    ∃ e, runOp policy slots mem op = .ok e ∧
      after = ⟨if e.ok then y else n,e.slots,e.mem⟩ := by
  cases run : runOp policy slots mem op <;> simp only [perform,run,Except.map] at ran <;> cases ran
  exact ⟨_,rfl,rfl⟩

private def opaquePlan : Thunk CallFrame.Plan := Thunk.pure {}

private def nextRead (q : CheckedProc) (c : Capture) : Nat → Nat → Bool
  | 0,_ => false
  | fuel+1,pc =>
    match q.code[pc]? with
    | some (.jump dst) => nextRead q c fuel dst
    | some (.step op y n) =>
      ordinary (.step op y n) && (needed c op ||
        (y == n && Flow.survives opaquePlan op true c.slot &&
          Flow.survives opaquePlan op false c.slot && nextRead q c fuel y))
    | _ => false

private theorem known (requires : nextRead q c fuel pc)
    (run : Provider.Execution p policy oracle ⟨q,pc,s⟩ ks m host result mem final) :
    c.ready s := by
  induction fuel generalizing pc s m with
  | zero => contradiction
  | succ fuel ih =>
    simp only [nextRead] at requires
    split at requires
    · rename_i dst site
      obtain ⟨_,ran,rest⟩ := next site rfl run
      cases ran
      exact ih requires rest
    · rename_i op y n site
      simp only [Bool.and_eq_true,Bool.or_eq_true] at requires
      obtain ⟨_,ran,rest⟩ := next site requires.1 run
      obtain ⟨result_,raw,rfl⟩ := afterStep ran
      rcases requires.2 with now|later
      · exact needed_ready now raw
      · obtain ⟨⟨⟨dst,yes⟩,no⟩,follow⟩ := later
        have eq := beq_iff_eq.mp dst
        have stay : Flow.survives opaquePlan op result_.ok c.slot := by
          cases result_.ok <;> assumption
        simp only [←eq,ite_self] at rest
        exact (c.same (by simp only [liveAt,Flow.keeps raw stay])).mpr (ih follow rest)
    · contradiction

/-- A straight path to the read cannot revisit a PC. -/
def demanded (q : CheckedProc) (c : Capture) (pc : Nat) := nextRead q c q.code.size pc

def Demand.held (frame : Frame) := ∀ c, demanded frame.proc c frame.pc → c.ready frame.slots

theorem Demand.follows (run : Provider.Execution p policy oracle f ks m host result mem final) : Demand.held f := by
  cases f
  exact fun _ required => known required run

theorem Capture.origin (c : Capture) (site : f.proc.code[f.pc]? = some (.step (c.op d) y n))
    (safe : (Machine.advance graph policy f stack mem).isOk) : c.ready f.slots := by
  rw [performed site c.ordinary] at safe
  cases run : runOp policy f.slots mem (c.op d)
  · simp [perform,run,Except.map,Except.isOk,Except.toBool] at safe
  · apply needed_ready _ run
    cases c <;> simp [needed,op]

end Vive.Compiler.Optimization
