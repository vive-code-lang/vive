-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Order.Compare
import Vive.Core.Reference.Library.Adapter.Snapshot

/-! A narrow argument can pass through typed copies and record fields.
    Recover its integer for each comparison and reuse the same order tests. -/
namespace Vive.Core.Reference.Library.Order

open Adapter
variable {q : Operation} {d : Domain} {k : Case q d}

private theorem transport (d : Domain) (w : UInt64) : intWord (d.read w) = w := by
  unfold Domain.read
  cases d.isSigned
  · change intWord (w.toNat : Int) = w
    rw [←IntDomain.decode_word]; exact IntRep.encode_decode64 false w
  · change intWord w.toBitVec.toInt = w
    rw [←IntRep.decode_i64]; exact IntRep.encode_decode64 true w

def resident (k : Case q d) (h : d.narrow = some t) : Snapshot.Resident (some t) (env k) :=
  ⟨fun _ => true,fun x i _ => by
    refine ⟨_,x.val.property t h i,?_⟩
    change d.value (x.request.arg i) = _
    simp only [Domain.value,h,Option.elim_some,transport]⟩

private theorem held (x : Input k) (h : d.narrow = some t) (s : Structured Mark ArgName)
    (live : s.object? a = some (.atom i)) :
    readInteger ((env k x).slots s) (.reg a) = .ok (x.request.arg i) := by
  have got := (env k x).held live
  change liveAt _ _ = .ok (d.value (x.request.arg i)) at got
  simp only [Domain.value,h,Option.elim_some] at got
  rw [←transport d (x.request.arg i)] at got ⊢
  exact Snapshot.read (x.val.property t h i) got

private theorem relation (x : Input k) (h : d.narrow = some t) (f : IR.Cmp) (i j : ArgName) :
    (IntOp.mk (Words.relation f) t.rep .word).eval (x.request.arg i) (x.request.arg j) =
      some (flag (f.eval ((env k x).scalar (operand f d i)) ((env k x).scalar (operand f d j)))) := by
  have value (n : ArgName) : t.rep.decode (x.request.arg n) = d.read (x.request.arg n) := by
    have eq := t.rep.decode_intWord _ (x.val.property t h n)
    rwa [transport] at eq
  rw [evaluates]
  cases f <;> simp [Words.relation,IntOp.eval,IntFn.checked,value,flag,Trial.value]
    <;> split <;> rfl

private def relation? (r : Reader (env k) p) (h : d.narrow = some t) (f : IR.Cmp) (s : Structured Mark ArgName) (m : Nat) :
    Option (Adapter.Effect (env k) (.scalar dst (.integer ⟨Words.relation f,t.rep,.word⟩ (.reg a) (.reg b))) s m) :=
  match h₁ : s.object? a,h₂ : s.object? b with
  | some (.atom i),some (.atom j) => do
    let ⟨yes,ok⟩ ← r.eitherOrder f (.ref (operand f d i)) (.ref (operand f d j))
    return ⟨true,s.set! dst (lit yes),m,fun x => by
      have eq := ok x
      change f.eval ((env k x).scalar (operand f d i)) ((env k x).scalar (operand f d j)) = yes at eq
      simp only [Env.put,runOp,scalarResult,held x h s h₁,held x h s h₂,relation x h f i j,eq,
        bind,Except.bind,pure,Except.pure,Option.map]
      rfl⟩
  | _,_ => none

def typed? (r : Reader (env k) p) (h : d.narrow = some t) (op : Op) (s : Structured Mark ArgName) (m : Nat) :
    Option (Adapter.Effect (env k) op s m) :=
  match op with
  | .scalar dst (.integer ⟨fn,src,out⟩ (.reg a) (.reg b)) => do
    if eq : src = t.rep ∧ out = .word then
      let z : Option (Adapter.Effect (env k) (.scalar dst (.integer ⟨fn,t.rep,.word⟩ (.reg a) (.reg b))) s m) :=
        match fn with
        | .eq => relation? r h .eq s m
        | .lt => relation? r h .lt s m
        | .le => relation? r h .le s m
        | _ => none
      let effect ← z
      return (by rw [eq.1,eq.2]; exact effect)
    else none
  | _ => none

end Vive.Core.Reference.Library.Order
