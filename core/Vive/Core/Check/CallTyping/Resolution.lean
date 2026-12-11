-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Permissions
import Vive.Core.Check.Names
import Vive.Core.Result.Lists

/-! The proof obligations that the resolver discharges before issuing
    a call, including its typed tuple and exact destination selection. -/
namespace Vive.Core.Check.CallTyping
open Result

def Brand (d f : Proc) (a s : Slot) :=
  a.brand = s.brand ∨ (d.origin = f.origin ∧
    a.brand.all (·.owner == f.origin) ∧ s.brand.all (·.owner == f.origin))

def Frame (d f : Proc) (bs : Substitution) (pair : Actual × Slot) :=
  let s := pair.2
  let v := slotAt d pair.1.1
  Brand d f v s ∧ ((!s.live ∧ v.ty.isWindow) → v.ty = s.ty.subst bs ∧ pair.1.2 = none)

def Access (d f : Proc) (ts : List Ty) (xs : List Actual) :=
  let ws := projections xs
  let bs := f.params.zip ts
  if ws.isEmpty then checkCallArgs (.ofProc d) (indices xs) (callArguments (indices xs) f.args bs) = .ok ()
  else checkWindowArgs (.ofProc d) (rows bs xs f.args) = .ok () ∧ checkPositionWindows f ws = .ok ()

structure Checks (p : Program) (d f : Proc) (ts : List Ty) (xs : List Actual) : Prop where
  size : ts.length = f.params.length
  formed : ∀ t ∈ ts, Typing.Formed (findDecl? p.records Record.name) d.params false t
  frame : ∀ a ∈ xs.zip f.args, Frame d f (f.params.zip ts) a
  access : Access d f ts xs

inductive Destination (p : Program) (methods : MethodLookup) (requested : Proc) (types : List Ty) : Proc → List Ty → Prop
  | direct (ordinary : requested.floatFamily = false) (choice : specialization methods requested types = .ok none) :
      Destination p methods requested types requested types
  | concrete (choice : specialization methods requested types = .ok (some f.name))
      (read : findProc p f.name = .ok f) (closed : f.params = []) : Destination p methods requested types f []

private theorem choose (ok : callTarget p ms requested types = .ok (f,ts)) :
    Destination p ms requested types f ts := by
  unfold callTarget at ok
  obtain ⟨key,selection,got⟩ := bind_ok ok
  cases key with
  | none =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj got)
    refine .direct ?_ selection
    cases h : requested.floatFamily
    · rfl
    simp only [specialization,h,if_true] at selection
    split at selection <;> cases selection
  | some name =>
    obtain ⟨target,read,got⟩ := bind_ok got
    split at got <;> try contradiction
    rename_i closed
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj got)
    have at_ : findDecl? p.procs Proc.name name = some target := by
      unfold findProc at read
      cases h : findDecl? p.procs Proc.name name <;> simp [h] at read
      exact congrArg some read
    rw [←(findDecl?_member at_).2] at read selection
    exact .concrete selection read (List.isEmpty_iff.mp closed)

private theorem one (ok : checkFrameArg (.ofProc d) original f bs i w arg = .ok ()) :
    Frame d f bs ((i,w),arg) ∧ (w.isSome → arg.ty.isByteView) := by
  simp only [checkFrameArg,Caller.ofProc,pure_bind] at ok
  split at ok <;> try contradiction
  rename_i win
  refine ⟨?_,fun h => by simpa [h] using win⟩
  have exact_ : (!arg.live ∧ (slotAt d i).ty.isWindow) → (slotAt d i).ty = arg.ty.subst bs ∧ w = none := by
    rintro ⟨fresh,view⟩
    simp only [fresh,view,Bool.true_and,if_true] at ok
    split at ok <;> try contradiction
    rename_i yes
    simpa only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] using yes
  refine ⟨?_,exact_⟩
  repeat' first | split at ok | contradiction
  all_goals
    rename_i given
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,and_assoc] at given
    rcases given with same | ⟨_,owner,left,right⟩
    · exact .inl same
    · exact .inr ⟨owner,owner ▸ left,owner ▸ right⟩

private theorem arguments (ok : checkFrameArgs (.ofProc d) requested target bs xs fs = .ok ()) (positions : Order i xs) :
    Sequence i xs fs ∧ ∀ a ∈ xs.zip fs, Frame d target bs a := by
  induction positions generalizing fs with
  | nil => cases fs <;> first | contradiction | exact ⟨.nil,by simp⟩
  | @cons j a xs at_ more ih =>
    cases fs with
    | nil => cases a; contradiction
    | cons s ss =>
      obtain ⟨n,w⟩ := a
      obtain ⟨_,hit,rest⟩ := bind_ok ok
      obtain ⟨here,byte⟩ := one hit
      obtain ⟨seq,holds⟩ := ih rest
      exact ⟨.cons (fun v h => ⟨at_ v h,byte (by change w = some v at h; simp [h])⟩) seq,
        List.forall_mem_cons.mpr ⟨here,holds⟩⟩

theorem resolved (ok : resolveCall p ms (.ofProc d) req ts xs = .ok op) (positions : Order 0 xs) :
    Requirements.checkArguments p.records req (req.params.zip ts) = .ok () ∧
    ∃ f us, Destination p ms req ts f us ∧ op = .call f.name us (indices xs) (projections xs) ∧
      Sequence 0 xs f.args ∧ Checks p d f us xs := by
  simp only [resolveCall,pure_bind] at ok
  split at ok <;> try contradiction
  rename_i count
  obtain ⟨_,types,ok⟩ := bind_ok ok
  obtain ⟨_,constraints,ok⟩ := bind_ok ok
  obtain ⟨⟨f,us⟩,dest,ok⟩ := bind_ok ok
  obtain ⟨_,frames,ok⟩ := bind_ok ok
  obtain ⟨seq,check_⟩ := arguments frames positions
  have route := choose dest
  have common : us.length = f.params.length ∧ ∀ t ∈ us, Typing.Formed (findDecl? p.records Record.name) d.params false t := by
    cases route with
    | direct => exact ⟨(eq_of_beq count).symm,fun _ mem => (validType_iff ..).mp (forM_ok types mem)⟩
    | concrete _ _ closed => simp [closed]
  have checked : Access d f us xs ∧ op = .call f.name us (indices xs) (projections xs) := by
    unfold Access indices projections
    split at ok
    · rename_i plain
      obtain ⟨_,yes,ok⟩ := bind_ok ok
      cases ok
      exact ⟨by simpa only [plain,if_true] using yes,rfl⟩
    · rename_i view
      obtain ⟨_,yes,ok⟩ := bind_ok ok
      obtain ⟨_,position,ok⟩ := bind_ok ok
      cases ok
      simp only [view,if_false]
      exact ⟨⟨yes,position⟩,True.intro⟩
  exact ⟨constraints,f,us,route,checked.2,seq,common.1,common.2,check_,checked.1⟩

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
