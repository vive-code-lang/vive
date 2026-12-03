-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Keys
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

def Publishes (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (args : Option α → Slots) (item : Option α) :=
  ∃ cost, Returns p pol cost (Machine.frame q (args none)) m item.isSome (args item) m

def outcome (m : Memory) (args : Option α → Slots) (item : Option α) : Post :=
  fun ok out t => ok = item.isSome ∧ out = args item ∧ t = m

namespace Item

def getBody : List Instr :=
  [.step (.borrowCell 2 0 (.reg 1)) 1 2,
   .ret true,
   .ret false]

def firstBody : List Instr :=
  [.step (.borrowCell 1 0 (.lit 0)) 1 2,
   .ret true,
   .ret false]

def lastBody : List Instr :=
  [.step (.len 2 0) 1 1,
   .step (.bin .sub 2 (.reg 2) (.lit 1)) 2 2,
   .step (.borrowCell 1 0 (.reg 2)) 3 4,
   .ret true,
   .ret false]

def emptyBody : List Instr :=
  [.step (.len 2 0) 1 1,
   .step (.select .eq 1 (.reg 2) (.lit 0) (.lit 1) (.lit 0)) 2 2,
   .ret true]

def args (v : View) (out : Option Value) := #[v.slot,out]
def indexed (v : View) (i : Nat) (out : Option Value) := #[v.slot,reg i,out]

variable {v : View} {s : Bank}

private theorem pick (site : q.code[pc]? = some (.step (.borrowCell d 0 a) y z))
    (yes : q.code[y]? = some (.ret true)) (no : q.code[z]? = some (.ret false))
    (index : i < UInt64.size) (source : liveAt (packed n s) 0 = .ok v.value) (arg_ : readArg (packed n s) a = .ok i.toUInt64)
    (vacant : Prefix (fields none) (packed n s)) (given : ∀ x, Prefix (fields (ref x)) (packed n (s.set d (ref x)))) :
    At p pol q n pc m s (outcome m fields (v.item? i)) := by
  refine lookup site index source arg_ ?_ ?_
  · intro h
    rw [View.item?,if_pos h]
    exact At.finish yes _ (given _) ⟨rfl,rfl,rfl⟩
  · intro h
    rw [View.item?,if_neg (by omega)]
    exact At.finish no _ vacant ⟨rfl,rfl,rfl⟩

theorem get (body : Body q getBody 0) (i : Nat) (fits : i < UInt64.size) :
    Publishes p pol q m (indexed v i) (v.item? i) := by
  let b := (Bank.empty.set 0 v.slot).set 1 (reg i)
  apply StructuralKeys.Owned.returns
  refine Produces.start body (s := b) (n := 3) ?_ rfl
  exact pick (v := v) (fields := indexed v i) (body.site 0) (body.site 1) (body.site 2) fits rfl rfl rfl fun _ => rfl

theorem first (body : Body q firstBody 0) : Publishes p pol q m (args v) (v.item? 0) := by
  apply StructuralKeys.Owned.returns
  refine Produces.start body (s := Bank.empty.set 0 v.slot) (n := 2) ?_ rfl
  exact pick (i := 0) (v := v) (fields := args v) (body.site 0) (body.site 1) (body.site 2) (by decide) rfl rfl rfl fun _ => rfl

theorem last (body : Body q lastBody 1) : Publishes p pol q m (args v) (v.item? (v.n-1)) := by
  let j := (v.n.toUInt64-1).toNat
  have asWord : v.n.toUInt64-1 = j.toUInt64 := UInt64.ofNat_toNat.symm
  have size := v.sized
  have same : v.item? (v.n-1) = v.item? j := by
    by_cases nonempty : 1 ≤ v.n
    · have eq : j = v.n-1 := by
        unfold j
        rw [show v.n.toUInt64-1 = (v.n-1).toUInt64 from Library.word_sub nonempty,UInt64.toNat_ofNat_of_lt' (by omega)]
      rw [eq]
    · simp [View.item?,show v.n = 0 by omega]
  rw [same]
  apply StructuralKeys.Owned.returns
  refine Produces.start body (s := Bank.empty.set 0 v.slot) (n := 3) ?_ rfl
  refine length (body.site 0) (v := v) rfl ?_
  refine At.compute (body.site 1) 2 asWord rfl ?_
  exact pick (i := j) (v := v) (fields := args v) (body.site 2) (body.site 3) (body.site 4) (UInt64.toNat_lt _) rfl rfl rfl fun _ => rfl

theorem empty (body : Body q emptyBody 1) : Decides p pol q m (args v) (v.n = 0) := by
  apply decideResult
  refine Produces.start body (s := Bank.empty.set 0 v.slot) (n := 3) ?_ rfl
  refine length (body.site 0) (v := v) rfl ?_
  refine At.selectEq (body.site 1) v.n.toUInt64 1 0 rfl rfl rfl (fun _ => rfl) ?_ ?_
  · intro eq
    have zero : v.n = 0 := by simpa [UInt64.toNat_ofNat_of_lt' v.sized] using congrArg UInt64.toNat eq
    exact At.finish (body.site 2) (args v (word 1)) rfl ⟨true,rfl,rfl,rfl,by simp [zero]⟩
  · intro neq
    have high : v.n ≠ 0 := fun h => neq (by rw [h]; rfl)
    exact At.finish (body.site 2) (args v (word 0)) rfl ⟨false,rfl,rfl,rfl,by simp [high]⟩

end Item

end ViveProofs.Libraries.Slices
