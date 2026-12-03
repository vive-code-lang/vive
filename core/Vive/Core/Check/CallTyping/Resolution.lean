-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Permissions
import Vive.Core.Result.Lists

/-! The proof obligations that the resolver discharges before issuing
    a call, including its typed tuple and exact destination selection. -/
namespace Vive.Core.Check.CallTyping
open Result

def Brand (d f : Proc) (a s : Slot) :=
  a.brand = s.brand ∨ (d.origin = f.origin ∧
    a.brand.all (·.owner == f.origin) ∧ s.brand.all (·.owner == f.origin))

def Frame (d f : Proc) (pair : Actual × Slot) :=
  let s := pair.2
  let v := slotAt d pair.1.1
  Brand d f v s ∧ ((!s.live ∧ s.ty.isByteView) → v.ty = s.ty ∧ pair.1.2 = none)

def Access (d f : Proc) (ts : List Ty) (xs : List Actual) :=
  let ws := projections xs
  let bs := f.params.zip ts
  if ws.isEmpty then checkCallArgs d (indices xs) (callArguments (indices xs) f.args bs) = .ok ()
  else checkWindowArgs d (rows bs xs f.args) = .ok () ∧ checkPositionWindows f ws = .ok ()

structure Checks (p : Program) (d f : Proc) (ts : List Ty) (xs : List Actual) : Prop where
  size : ts.length = f.params.length
  formed : ∀ t ∈ ts, Typing.Formed (findDecl? p.records Record.name) d.params false t
  constraints : Requirements.checkArguments p.records f (f.params.zip ts) = .ok ()
  frame : ∀ a ∈ xs.zip f.args, Frame d f a
  access : Access d f ts xs

inductive Destination (methods : MethodTable) (f : Proc) (ts : List Ty) : String → List Ty → Prop
  | direct (plain : f.floatFamily = false) : Destination methods f ts f.name ts
  | fixed (chosen : methods.target? f.name ts = some target) : Destination methods f ts target []
  | family (isFamily : f.floatFamily) (precision : ts = [.fp width]) :
      Destination methods f ts (f.floatInstanceName width) []

theorem resolved (ok : resolveCall p ms d f ts xs = .ok op) :
    Checks p d f ts xs ∧ ∃ n us, Destination ms f ts n us ∧ op = .call n us (indices xs) (projections xs) := by
  simp only [resolveCall,pure_bind] at ok
  split at ok <;> try contradiction
  rename_i count
  obtain ⟨_,types,ok⟩ := bind_ok ok
  obtain ⟨_,constraints,ok⟩ := bind_ok ok
  obtain ⟨_,frames,ok⟩ := bind_ok ok
  have checked : ∀ a ∈ xs.zip f.args, Frame d f a := by
    apply each (p := Frame d f) frames
    rintro ⟨⟨i,w⟩,s⟩ _ _ h
    have exact_ : (!s.live ∧ s.ty.isByteView) → (slotAt d i).ty = s.ty ∧ w = none := by
      rintro ⟨fresh,view⟩
      simp only [fresh,view,Bool.true_and,if_true] at h
      split at h <;> try contradiction
      rename_i yes
      simpa only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] using yes
    have allow : Brand d f (slotAt d i) s := by
      repeat' first | split at h | contradiction
      all_goals
        rename_i given
        simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,and_assoc] at given
        rcases given with same | ⟨owner,left,right⟩
        · exact .inl same
        · exact .inr ⟨owner,owner ▸ left,owner ▸ right⟩
    repeat' first | split at h | contradiction
    all_goals cases h; exact ⟨⟨_,rfl⟩,allow,exact_⟩
  have core : Access d f ts xs → Checks p d f ts xs :=
    fun read => ⟨(eq_of_beq count).symm,fun ty mem => (validTy_iff p).mp (forM_ok types mem),constraints,checked,read⟩
  have access : Access d f ts xs := by
    unfold Access indices projections
    split at ok
    · rename_i plain
      obtain ⟨_,ok,_⟩ := bind_ok ok
      simpa only [plain,if_true] using ok
    · rename_i view
      obtain ⟨_,ok,rest⟩ := bind_ok ok
      obtain ⟨_,position,_⟩ := bind_ok rest
      simp only [view,if_false]
      exact ⟨ok,position⟩
  refine ⟨core access,?_⟩
  split at ok <;> repeat' obtain ⟨_,_,ok⟩ := bind_ok ok
  all_goals
    split at ok
    · rename_i fam
      split at ok <;> try contradiction
      cases ok
      exact ⟨_,_,.family fam rfl,rfl⟩
    · rename_i ord
      have plain := Bool.eq_false_iff.mpr ord
      repeat' split at ok
      all_goals cases ok; first | exact ⟨_,_,.direct plain,rfl⟩ | exact ⟨_,_,.fixed (by assumption),rfl⟩

theorem Checks.permissions (h : Checks p d f ts xs) (seq : Sequence 0 xs f.args) :
    Permissions d (rows (f.params.zip ts) xs f.args) ∧ checkPositionWindows f (projections xs) = .ok () := by
  have ok := h.access
  simp only [Access] at ok
  split at ok
  · rename_i plain
    have nil : projections xs = [] := List.isEmpty_iff.mp plain
    exact ⟨unwindowed seq nil ok,by rw [nil]; rfl⟩
  · exact ⟨windowed ok.1,ok.2⟩

end Vive.Core.Check.CallTyping
