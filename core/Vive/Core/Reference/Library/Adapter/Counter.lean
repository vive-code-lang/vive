-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Adapter.Structure

/-! Check a single word field increment with overflow refusal and a
    nonzero postcondition. Neither exit consumes the increment. -/
namespace Vive.Core.Reference.Library.Adapter.Counter

structure Input where
  before : UInt64
  delta : UInt64
  older : UInt64
  mem : Memory
  policy : RunPolicy

def record (n : UInt64) := Value.record [.word n]

namespace Input
variable (x : Input)
def sum := x.before+x.delta
def fits := decide (x.before ≤ x.sum)
def ok := x.fits && x.sum != 0
def after := if x.fits then x.sum else x.before
def args (save : Bool) (n previous : UInt64) :=
  let values := #[some (record n),word x.delta]
  if save then values.push (some (record previous)) else values
def spec (save : Bool) : Call := ⟨x.args save x.before x.older,x.mem,x.policy,0,x.ok,x.args save x.after x.before,x.mem⟩
theorem fits_iff : x.fits ↔ x.before.toNat+x.delta.toNat<2^64 := by
  simp only [fits,decide_eq_true_eq,sum,UInt64.le_iff_toNat_le,UInt64.toNat_add]
  have := x.before.toNat_lt
  have := x.delta.toNat_lt
  omega
theorem refused (no : x.ok=false) : x.after=x.before := by
  unfold after
  split
  · rename_i valid
    have zero : x.sum=0 := by simpa [ok,valid] using no
    have le : x.before.toNat ≤ x.sum.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true valid)
    exact UInt64.toNat_inj.mp (Nat.le_antisymm (by simp [zero]) le)
  · rfl
end Input

private inductive Mark where | before | delta | sum | older deriving DecidableEq
private abbrev Arm := Bool × Bool
private def classify (x : Input) := (x.fits,x.sum==0)
private def env (b : Arm) (x : Sample classify b) : Env Mark Empty :=
  {scalar | .before => x.val.before | .delta => x.val.delta | .sum => x.val.sum | .older => x.val.older
   object:=Empty.elim,policy:=x.val.policy,memory:=fun _=>x.val.mem,units:=0}
private abbrev world (b : Arm) := World.structured (env b)
private def args (save : Bool) (v old : Mark) : Structured Mark Empty :=
  let item (k : Mark) : Symbol Mark (Payload Mark Empty) := .object (.tuple [.word (.ref k)])
  let values := #[item v,.word (.ref .delta)]
  if save then values.push (item old) else values
private def pattern (save : Bool) (b : Arm) : Pattern Mark (Payload Mark Empty) :=
  ⟨args save .before .older,b.1 && !b.2,args save (if b.1 then .sum else .before) .before,0⟩

private theorem meaning (save : Bool) (b : Arm) (x : Sample classify b) : (pattern save b).eval (world b x)=x.val.spec save := by
  have fits : x.val.fits=b.1 := congrArg Prod.fst x.property
  have zero : (x.val.sum==0)=b.2 := congrArg Prod.snd x.property
  unfold Input.spec Input.ok Input.after bne
  rw [fits,zero];rcases b with ⟨_ | _,z⟩ <;>cases save <;>rfl

private def compare (b : Arm) (op : IR.Cmp) (i j : Number Mark) : Option (Comparison (world b) op i j) :=
  match op,i,j with
  | .le,.ref .before,.ref .sum => some ⟨b.1,fun x => congrArg Prod.fst x.property⟩
  | .eq,.ref .sum,.lit 0 => some ⟨b.2,fun x => congrArg Prod.snd x.property⟩
  | _,_,_ => none

private def calculate (b : Arm) (op : IR.Bin) (i j : Number Mark) : Option (Calculation (world b) op i j) :=
  match op,i,j with
  | .add,.ref .before,.ref .delta => some ⟨.ref .sum,fun _=>rfl⟩
  | _,_,_ => none

private def paths (save : Bool) (p : Checked) : Cases (fun x=>Input.spec x save) Arm Mark (Payload Mark Empty) p :=
  ⟨[(false,false),(false,true),(true,false),(true,true)],by rintro ⟨_ | _,_ | _⟩ <;>decide,
   classify,world,pattern save,meaning save,fun b=>{primitive:=structured? (env b),compare:=compare b,calculate:=calculate b}⟩

def certify? (save : Bool) (p : Checked) (q : CheckedProc) := (paths save p).certify? q

end Vive.Core.Reference.Library.Adapter.Counter
