-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Capacity.Slots
import Vive.Core.Reference.Library.WordVector.Capacity.Primitives

/-! Pair storage primitives with the independently chosen capacity and
    allocator history. Each allocated owner is represented as one slot. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Capacity
open Adapter

variable {s : Label} {q : Operation} {f : Frame}

private theorem original (x : Input q s) (h : f.object? i = some .original) :
    liveAt ((env x).slots f) i = .ok x.val.vec.owner := (env x).held h
private theorem held (x : Input q s) (h : f.object? i = some .original) :
    Buffer.Holds ((env x).slots f) i x.val.vec := .inl (original x h)

private theorem written (x : Input q s) :
    (q.result x.val).write ((env x).slots f) i =
      ⟨s.ok,(env x).slots (f.set! i (.object .updated)),(env x).memory 1⟩ := by
  rw [Outcome.write,x.ok,Env.put]; rfl

private theorem result (x : Input q s) (h : q.choose s.tests = route) : q.result x.val = route.run x.val := by
  rw [Operation.result,x.route,h]

private def Route.expandArg : Route → Option (Number Mark)
  | .exact => some (.ref .required) | .geometric => some (.ref .growth) | _ => none
private def Route.shrinkArg : Route → Option (Number Mark)
  | .lower => some (.ref .arg) | .compact => some (.lit 0) | _ => none

private theorem reserve (x : Input q s) (src : f.object? i = some .original)
    (arg : f.number? a = some n) (choose : (q.choose s.tests).expandArg = some n) :
    runOp x.val.policy ((env x).slots f) x.val.mem (.reserve i a) =
      .ok ⟨s.ok,(env x).slots (f.set! i (.object .updated)),(env x).memory 1⟩ := by
  rw [←written x,reserve_op (original x src) ((env x).arg arg)]
  cases h : q.choose s.tests <;> simp [h,Route.expandArg] at choose
  · subst n
    have ok := Operation.geom (x.route.trans h)
    rw [result x h]
    change Except.ok ((expand x.val (growth x.val.vec.cap).toUInt64.toNat).write _ _) = _
    rw [UInt64.toNat_ofNat_of_lt' ok]; rfl
  · subst n
    have ok := Operation.needed (x.route.trans h)
    rw [result x h]
    change Except.ok ((expand x.val (required x.val).toUInt64.toNat).write _ _) = _
    rw [UInt64.toNat_ofNat_of_lt' ok]; rfl

private theorem lower (x : Input q s) (src : f.object? i = some .original)
    (arg : f.number? a = some n) (choose : (q.choose s.tests).shrinkArg = some n) :
    runOp x.val.policy ((env x).slots f) x.val.mem (.shrinkTo i a) =
      .ok ⟨s.ok,(env x).slots (f.set! i (.object .updated)),(env x).memory 1⟩ := by
  rw [←written x,shrink_op (original x src) ((env x).arg arg)]
  cases h : q.choose s.tests <;> simp [h,Route.shrinkArg] at choose
  all_goals subst n; rw [result x h]; rfl

def primitive (q : Operation) (s : Label) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (q := q) (s := s)) op f m) :=
  match op,m with
  | .len dst src,m =>
    if h : f.object? src = some .original then
      some ⟨true,f.set! dst (reg .len),m,fun x => by
        dsimp only; rw [(held x h).len_op,Env.put]; rfl⟩ else none
  | .capacity dst src,m =>
    if h : f.object? src = some .original then
      some ⟨true,f.set! dst (reg .cap),m,fun x => by
        dsimp only; rw [(held x h).cap_op,Env.put]; rfl⟩ else none
  | .reserve i arg,0 => do
    let target ← (q.choose s.tests).expandArg
    if h : f.object? i = some .original ∧ f.number? arg = some target ∧ (q.choose s.tests).expandArg = some target then
      return ⟨s.ok,f.set! i (.object .updated),1,fun x => reserve x h.1 h.2.1 h.2.2⟩
    none
  | .shrinkTo i arg,0 => do
    let target ← (q.choose s.tests).shrinkArg
    if h : f.object? i = some .original ∧ f.number? arg = some target ∧ (q.choose s.tests).shrinkArg = some target then
      return ⟨s.ok,f.set! i (.object .updated),1,fun x => lower x h.1 h.2.1 h.2.2⟩
    none
  | _,_ => none

end Capacity

end Vive.Core.Reference.Library.WordVector
