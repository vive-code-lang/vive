-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Growth.Model

/-! Verify the selected single growth step for shifts one and
    two. The division and shift establish the exact threshold
    before the left shift and the minimum-width selection. -/
namespace Vive.Core.Reference.Library.WordSet.Growth

open Adapter
namespace Step
def product (q : Bool) (x : Input) := x.cap*factor q
theorem prod_fit (q : Bool) (x : Input) (ok : possible q x.cap) : product q x < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.le_max_right ..) (cap_fit (bounded ok))
private theorem math (q : Bool) (x : Input) :
    IR.Bin.shl.eval x.cap.toUInt64 (shift q)=(product q x).toUInt64 := by
  have lt := cap_fit x.valid
  have e : 2 ^ (((shift q % 64).toNat) % 64) = factor q := by cases q <;> decide
  apply UInt64.toNat_inj.mp
  rw [IR.Bin.eval,UInt64.toNat_shiftLeft,UInt64.toNat_ofNat_of_lt' lt,Nat.shiftLeft_eq,e]; rfl

inductive Stage where | refused | four | raised deriving DecidableEq
def ok (s : Stage) := decide (s ≠ .refused)
def pick (q : Bool) (x : Input) := if possible q x.cap then if product q x < 4 then Stage.four else .raised else .refused
abbrev Group q := Sample (pick q)
private theorem active (x : Group q s) : possible q x.val.cap ↔ s≠.refused := by
  obtain ⟨x,rfl⟩ := x
  change possible q x.cap ↔ pick q x ≠ _
  unfold pick; split
  · split <;> simp_all
  · simp_all
private theorem tiny (x : Group q s) (h : s≠.refused) : product q x.val < 4 ↔ s=.four := by
  have yes := (active x).mpr h
  obtain ⟨x,rfl⟩ := x
  change possible q x.cap at yes
  change product q x < 4 ↔ pick q x = _
  simp [pick,yes]

def env q (s : Stage) (x : Group q s) : Env Bool Unit where
  scalar b := (if b then product q x.val else x.val.cap).toUInt64
  object _ := .word 0
  memory _ := x.val.mem
  policy := x.val.policy
abbrev Slot := Symbol Bool Unit
def lit (n : UInt64) : Slot := .word (.lit n)
def reg (b : Bool) : Slot := .word (.ref b)
def slot : Stage → Slot | .refused => reg false | .four => lit 4 | .raised => reg true
def pat (q : Bool) (s : Stage) : Pattern Bool Unit :=
  ⟨#[reg false,lit (shift q)],ok s,#[slot s,lit (shift q)],0⟩
private theorem meaning (q : Bool) (s : Stage) (x : Group q s) : (pat q s).eval (env q s x)=stepSpec q x.val := by
  have h := active x
  unfold stepSpec Input.step once
  cases s
  · rw [if_neg (mt h.mp (by simp))]; rfl
  · have n := (tiny x (by decide)).mpr rfl
    unfold product at n
    rw [if_pos (h.mpr (by decide)),size,Nat.max_eq_left (Nat.le_of_lt n)]; rfl
  · have n := mt (tiny x (by decide)).mp (by decide)
    unfold product at n
    rw [if_pos (h.mpr (by decide)),size,Nat.max_eq_right (Nat.le_of_not_gt n)]; rfl

def threshold (q : Bool) := (limit/factor q).toUInt64
private theorem threshold_ (x : Group q s) : IR.Cmp.le.eval x.val.cap.toUInt64 (threshold q)=ok s := by
  have cap := cap_fit x.val.valid
  have fit : limit/factor q < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by decide)
  simp only [IR.Cmp.eval,threshold,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' cap,UInt64.toNat_ofNat_of_lt' fit]
  exact decide_eq_decide.mpr (active x)
private theorem four (x : Group q s) (h : s≠.refused) :
    IR.Cmp.lt.eval (product q x.val).toUInt64 4=decide (s=.four) := by
  simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (prod_fit _ _ ((active x).mpr h))]
  exact decide_eq_decide.mpr (tiny x h)

private def prim (q : Bool) (s : Stage) (op : Op) (f : Template Bool Unit) (m) : Option (Adapter.Effect (env q s) op f m) :=
  match op with
  | .divmod i j (.lit a) (.lit b) =>
    if h : b≠0 then some ⟨true,(f.set! i (lit (a/b))).set! j (lit (a%b)),m,fun _ => by
      simp only [runOp,readArg,beq_iff_eq,if_neg h,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩ else none
  | _ => none
private def paths (p : Checked) (q : Bool) : Cases (stepSpec q) Stage Bool Unit p where
  all := [.refused,.four,.raised]
  covers := by intro s; cases s <;> decide
  classify := pick q
  world := env q
  pattern := pat q
  meaning := meaning q
  reader s := {
    primitive := prim q s
    calculate op a b := match op,a,b with
      | .shl,.ref false,.lit n => if h : n=shift q then some ⟨.ref true,fun x => by subst n; exact math q x.val⟩ else none
      | _,_,_ => none
    compare op a b := match op,a,b with
      | .le,.ref false,.lit n => if h : n=threshold q then some ⟨ok s,fun x => by subst n; exact threshold_ x⟩ else none
      | .lt,.ref true,.lit n =>
        if h : n=4 ∧ s≠.refused then some ⟨decide (s=.four),fun x => by obtain ⟨rfl,yes⟩ := h; exact four x yes⟩ else none
      | _,_,_ => none }
abbrev Worker (b) (p : Checked) (proc : CheckedProc) := Implementation (stepSpec b) p proc
def raw? (b) (p : Checked) (proc : CheckedProc) : Option (Worker b p proc) := (paths p b).certify? proc
end Step

end Vive.Core.Reference.Library.WordSet.Growth
