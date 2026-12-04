-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Preheader.Model
import Vive.Core.Native.ViewC.Group.Occupancy

/-! Each preheader reads available words and descriptor lengths at
    its exact source PC. The local count appears only after the
    count expression has initialized it. -/
namespace Vive.Core.Native.ViewC.Group.Preheader
open C.Scalar (Expr Place Binary)
open C.Views.Preheader (Clause Guard)
variable {p : Checked}

inductive Term (f : Member p texts) (pc : Nat) (counted : Bool) : Expr → Prop where
  | literal (x : UInt64) : Term f pc counted (.literal .u64 x.toNat)
  | laps (ok : counted) : Term f pc counted (.load (.outer (.name "laps")))
  | slot (hit : C.Views.word? f.worker.vars key = some i) (distinct : key ≠ .name "laps") (read : occupiedSlot f pc i .word) :
      Term f pc counted (.load (.outer key))
  | extent (hit : C.Views.view? f.worker.vars key = some i) (read : occupiedSlot f pc i .bytes) :
      Term f pc counted (.load (.outer (.field key "len")))
  | add (x : Term f pc counted a) (y : Term f pc counted b) : Term f pc counted (.binary .add a b)
  | sub (x : Term f pc counted a) (y : Term f pc counted b) : Term f pc counted (.binary .sub a b)
  | mul (x : Term f pc counted a) (y : Term f pc counted b) : Term f pc counted (.binary .mul a b)
  | shift (x : Term f pc counted e) (k : UInt64) : Term f pc counted (.binary .shl e (.binary .band (.literal .u64 k.toNat) (.literal .int 63)))
  | div (x : Term f pc counted a) (n : UInt64) (pos : n ≠ 0) : Term f pc counted (.binary .div a (.literal .u64 n.toNat))

variable (f : Member p texts) (pc : Nat) (counted : Bool)

private def slot? (key : Place) : Option (PLift (Term f pc counted (.load (.outer key)))) := do
  if same : key = .name "laps" then
    if ok : counted then return ⟨same.symm ▸ .laps ok⟩
    none
  else
    match key with
    | .field p "len" =>
      match eq : C.Views.view? f.worker.vars p with
      | some i =>
        if ok : occupiedSlot f pc i .bytes then some ⟨.extent eq ok⟩ else none
      | none => none
    | k =>
      match eq : C.Views.word? f.worker.vars k with
      | some i =>
        if ok : occupiedSlot f pc i .word then some ⟨.slot eq same ok⟩ else none
      | none => none

def term? : (e : Expr) → Option (PLift (Term f pc counted e))
  | .load (.outer key) => slot? f pc counted key
  | .binary .add x y => do return ⟨.add (← term? x).down (← term? y).down⟩
  | .binary .sub x y => do return ⟨.sub (← term? x).down (← term? y).down⟩
  | .binary .mul x y => do return ⟨.mul (← term? x).down (← term? y).down⟩
  | .binary .shl x (.binary .band (.literal t n) (.literal .int 63)) => do
    let w := n.toNat.toUInt64
    if hit : Expr.literal t n = .literal .u64 w.toNat then return ⟨hit.symm ▸ .shift (← term? x).down w⟩
    none
  | .binary .div x (.literal t n) => do
    let w := n.toNat.toUInt64
    if hit : Expr.literal t n = .literal .u64 w.toNat then
      if pos : w ≠ 0 then return ⟨hit.symm ▸ .div (← term? x).down w pos⟩
    none
  | .literal t n =>
    let w := n.toNat.toUInt64
    if hit : Expr.literal t n = .literal .u64 w.toNat then some ⟨hit.symm ▸ .literal w⟩ else none
  | _ => none

def relation : Binary → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

inductive Test (f : Member p texts) (pc : Nat) (counted : Bool) : Expr → Prop where
  | compare (cmp : relation op) (a : Term f pc counted l) (b : Term f pc counted r) :
      Test f pc counted (.binary op l r)
  | both (a : Test f pc counted x) (b : Test f pc counted y) : Test f pc counted (.andAlso x y)

private def test? : (e : Expr) → Option (PLift (Test f pc counted e))
  | .andAlso x y => do return ⟨.both (← test? x).down (← test? y).down⟩
  | .binary op x y => do
    if rel : relation op then return ⟨.compare rel (← term? f pc counted x).down (← term? f pc counted y).down⟩
    none
  | _ => none

def valid (c : C.Scalar.Ordered.Count) := match c with
  | .inline a b => Term f pc false a ∧ Term f pc false b
  | .runtime a b config => Term f pc false a ∧ Term f pc false b ∧ config.step ≠ 0

private def count? : (c : C.Scalar.Ordered.Count) → Option (PLift (valid f pc c))
  | .inline a b => do return ⟨(← term? f pc false a).down,(← term? f pc false b).down⟩
  | .runtime a b p => do
    if nz : p.step ≠ 0 then return ⟨(← term? f pc false a).down,(← term? f pc false b).down,nz⟩
    none

def prepared (c : Clause) := match c with
  | .scalar e => Test f pc true e
  | .window span => Term f pc true span.extent ∧ Term f pc true span.base

private def after? : (c : Clause) → Option (PLift (prepared f pc c))
  | .scalar e => test? f pc true e
  | .window w => do return ⟨(← term? f pc true w.extent).down,(← term? f pc true w.base).down⟩

structure Ready (f : Member p texts) (pc : Nat) (g : Guard) : Prop where
  fresh : f.worker.vars.all (·.name != "laps")
  before : ∀ e ∈ g.before, Test f pc false e
  count : valid f pc g.count
  after : ∀ c ∈ g.after, prepared f pc c

private def all? {r : α → Prop} (check : ∀ e, Option (PLift (r e))) : (es : List α) → Option (PLift (∀ x ∈ es, r x))
  | [] => some ⟨by simp⟩
  | e::tail => do return ⟨List.forall_mem_cons.mpr ⟨(← check e).down,(← all? check tail).down⟩⟩

def ready? (g : Guard) : Option (PLift (Ready f pc g)) := do
  if fresh : f.worker.vars.all (·.name != "laps") then
    return ⟨fresh,(← all? (test? f pc false) g.before).down,(← count? f pc g.count).down,(← all? (after? f pc) g.after).down⟩
  none
end Vive.Core.Native.ViewC.Group.Preheader
