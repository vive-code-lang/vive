-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ReferenceFacts
import Vive.Core.Reference.Library.Dialogue.Action

/-! Read a length, allocate result storage, or finish an arena
    using the actual primitive semantics on the bound operand. -/
namespace Vive.Core.Reference.Library.Dialogue

open Adapter (Number)
variable {s : Cells} {e : Env}

private theorem write (x : Cell) :
    e.slots (s.set! i x) = (e.slots s).set! i ((world e).value x) := (world e).put s i x

private def length_ (hit : s.object? i = some obj) : Action (.len d i) s where
  prim := .length
  args := #[.object obj]
  after _ := (shifted s).set! d (wordAt 0 0)
  plain := fun _ _ _ _ h => by cases h
  apply := by
    intro e
    have same : readLength (e.slots s) i = readLength (e.slots #[.object obj]) 0 :=
      readLength_congr ((world e).held hit)
    simp only [Primitive.code,runOp,same]
    cases readLength (e.slots #[.object obj]) 0
    · rfl
    · simp only [bind,Except.bind,pure,Except.pure,Except.map,patch,write,Env.shifted]
      rfl

private def finish (hit : s.object? i = some obj) : Action (.destination (.finish d i)) s where
  prim := .finish
  args := #[.object obj]
  after _ := ((shifted s).set! i .vacant).set! d (itemAt 0 0)
  plain := fun _ _ _ _ h => by cases h
  apply := by
    intro e
    have same : Reference.arena (e.slots s) i = Reference.arena (e.slots #[.object obj]) 0 := by
      have h : liveAt (e.slots #[.object obj]) 0 = .ok ((world e).object obj) := rfl
      simp only [Reference.arena,(world e).held hit,h]
    simp only [Primitive.code,runOp,destinationOp,same]
    cases Reference.arena (e.slots #[.object obj]) 0
    · rfl
    · simp only [bind,Except.bind,pure,Except.pure,Except.map,patch]
      simp only [write,Env.shifted]
      rfl

private def stored (s : Cells) (d : Nat) (ok : Bool) :=
  if ok then (shifted s).set! d (itemAt 0 0) else shifted s

private theorem size_ (a : Number Scalar) : readArg (e.slots #[.word a]) (.reg 0) = .ok ((world e).number a) := rfl

private def allocation (pooled : Bool) (dst : Nat) (cap : Arg) : Op :=
  if pooled then .destination (.prepare dst cap) else .sinit dst cap

private def allocate (pooled : Bool) (h : s.number? cap = some n) : Action (allocation pooled d cap) s where
  prim := if pooled then .prepare else .initialize
  args := #[.word n]
  after := stored s d
  plain := fun _ _ _ _ h => by cases pooled <;> cases h
  apply := by
    intro e
    cases pooled <;>
      simp only [allocation,Bool.false_eq_true,↓reduceIte,Primitive.code,runOp,destinationOp,(world e).arg h,size_,bind,Except.bind]
    all_goals
      cases Reference.request e.policy e.mem ((world e).number n).toNat with
      | mk allowed mem =>
        cases allowed <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
          pure,Except.pure,Except.map,patch,stored,Env.shifted,write]
        rfl


private theorem interpreted (n : Number Scalar) : (Scalar.of n).eval e = (world e).number n := by cases n <;> rfl

private def later : Scalar → Scalar → Bool
  | .slot a, .slot b => compare a b == .gt
  | _,_ => false

private theorem least (f : IR.Cmp) (h : f ≠ .eq) (x y : UInt64) :
    (if f.eval x y then x else y).toNat = min x.toNat y.toNat := by
  cases f <;> simp_all [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] <;>
    split <;> omega

/-- Order two supplied words by their slots when recording their minimum. -/
private def ordered (f : IR.Cmp) (a b x y : Scalar) :
    {v : Scalar // ∀ e, v.eval e = (Scalar.select f a b x y).eval e} :=
  if h : f ≠ .eq ∧ x = a ∧ y = b then
    ⟨if later a b then .select .lt b a b a else .select .lt a b a b,fun e => by
      rw [h.2.1,h.2.2]
      split <;> apply UInt64.toNat_inj.mp <;>
        simp only [Scalar.eval,least f h.1,least .lt (by decide),Nat.min_comm]⟩
  else ⟨.select f a b x y,fun _ => rfl⟩

def select? (s : Cells) (op : Op) : Option (Adapter.Effect world op s 0) :=
  match op with
  | .select f d lhs rhs yes no => do
    let ⟨a,ha⟩ ← Adapter.Reader.number s lhs
    let ⟨b,hb⟩ ← Adapter.Reader.number s rhs
    let ⟨x,hx⟩ ← Adapter.Reader.number s yes
    let ⟨y,hy⟩ ← Adapter.Reader.number s no
    let ⟨value,eval⟩ := ordered f (.of a) (.of b) (.of x) (.of y)
    return ⟨true,s.set! d (.word (.ref value)),0,fun e => by
      simp only [runOp,(world e).arg ha,(world e).arg hb,Adapter.Env.put,Adapter.Env.value,bind,Except.bind]
      have eq : (world e).number (.ref value) = (if f.eval ((world e).number a) ((world e).number b)
          then (world e).number x else (world e).number y) := by
        change value.eval e = _
        rw [eval];simp only [Scalar.eval,interpreted]
      rw [eq]
      cases f.eval ((world e).number a) ((world e).number b) <;>
        simp only [Bool.false_eq_true,↓reduceIte,(world e).arg hx,(world e).arg hy,pure,Except.pure]⟩
  | _ => none

def action? (s : Cells) : (op : Op) → Option (Action op s)
  | .len _ i => (Adapter.Reader.object s i).map (fun v => length_ v.property)
  | .sinit _ cap => (Adapter.Reader.number s cap).map (fun n => allocate false n.property)
  | .destination (.prepare _ cap) => (Adapter.Reader.number s cap).map (fun n => allocate true n.property)
  | .destination (.finish _ i) => (Adapter.Reader.object s i).map (fun v => finish v.property)
  | _ => none

end Vive.Core.Reference.Library.Dialogue
