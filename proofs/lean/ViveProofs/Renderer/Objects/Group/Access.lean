-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ElementCheckProof
import ViveProofs.Renderer.Objects.Group.States
import ViveProofs.Renderer.Objects.Group.Singles
import ViveProofs.Renderer.Views.Group.Access

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open ObjectC.Machine (Follows writesSlot)
open ViewC.Group (Staged AccessPlan)
variable {p : Checked} {u : C.TranslationUnit} {root sym : String} {im : Image p root sym u}
variable {f : Member p u} {init s : Slots} {pc : Nat} {ls : List C.Objects.Group.Saved}
variable {notes : Core.Typing.Notes} {policy : RunPolicy} {base : C.Objects.Machine.Bases} {m : Memory}
variable (cur : Current im notes policy base m f init pc s c ls) (stack : Stack im notes policy base m f init ks ls)

include stack in
/-- The C caller stack witnesses every window-producing invocation
    from the selected export, with the actual source argument cells. -/
theorem arrival : ∃ first, Provider.Arrival p policy grant im.proc first f.proc init := by
  induction stack with
  | root => exact ⟨_,.root⟩
  | push edge site _ before prep _ ih =>
    obtain ⟨first,path⟩ := ih
    exact ⟨first,.called path (.lift before.history) .current site prep (source _)⟩

include cur in
private theorem shape : init.size = f.proc.decl.slots.length := by
  have path : ViewC.Group.StagedPath p policy f.proc init pc s := .lift cur.history
  rw [←path.frame_size,cur.store.width]
  simp [Image.context,Member.scope,ObjectC.Machine.scope]

include cur stack in
/-- A byte operation inherits both range proofs from the complete
    call path, including sliced descriptors of object fields. -/
theorem access (plan : AccessPlan p root f.proc) (pass : permitted plan (im.context f) pc t y n op)
    (ran : runOp policy s m op = .ok out) :
    Follows (im.context f) base m c (writesSlot op) out (C.label y) (C.label n)
      (t.eval (im.context f).vars c m.regions base) := by
  obtain ⟨bounds,size,h,inside,fits⟩ := pass
  obtain ⟨_,ready⟩ := arrival (grant := Staged p) stack
  exact single cur.store h
    (fun skip => Renderer.Views.Group.positionOnPath plan im.named ready (.lift cur.history) (shape cur) (inside skip))
    (fun skip => Renderer.Views.Group.narrowOnPath plan (.lift cur.history) (fits skip)) ran

private def HasStorage (s : Slots) := ∀ i v, readByteView s i = .ok v → v.external

private theorem storage (h : ObjectC.Partition.Tracked ctx base m part s c) : HasStorage s := by
  intro i v read
  have hit := readByteView_iff.mp read
  rw [CallInventory.value_eq_join] at hit
  cases found : s[i]? <;> simp [found] at hit
  subst_vars
  have live := (h i _ found).resolve_right (by rintro ⟨_,_,no⟩; cases no)
  cases live with
  | member _ _ _ _ _ value => cases value with | scalar h _ => cases h.1
  | individual _ rep =>
    generalize ctx.kind i = kind at rep
    cases rep with
    | number h _ => cases h
    | view _ => rfl
    | packed _ value => cases value with | scalar h _ => cases h.1
    | incoming h => cases h

private theorem succeeds (form : op matches .byteLoad .. | .byteStore ..)
    (pos : Renderer.Views.Positioned s op) (fit : Renderer.Views.Narrow s op)
    (got : runOp policy s m op = .ok effect) (storage : HasStorage effect.slots) : effect.ok = true := by
  cases op <;> try contradiction
  case byteLoad dst src idx l =>
    obtain ⟨v,view,more⟩ := Result.bind_ok got
    obtain ⟨i,read,_⟩ := Result.bind_ok more
    have h := pos (width := l.bytes) rfl view read
    simp [runOp,view,read,Nat.not_lt.mpr h,bind,Except.bind,pure,Except.pure] at got
    cases got; rfl
  case byteStore dst idx rhs l =>
    obtain ⟨v,view,more⟩ := Result.bind_ok got
    obtain ⟨i,read,tail⟩ := Result.bind_ok more
    obtain ⟨w,val,_⟩ := Result.bind_ok tail
    by_cases ext : v.external
    · rw [RepeatedStores.run_store_field view read val (pos (width := l.bytes) rfl view read) (fit val) ext] at got
      cases got; rfl
    · rw [RepeatedStores.refused_immutable view read val ext] at got
      cases got
      exact (ext (storage _ _ view)).elim

open FrameOccupancy.Composition in
private theorem fixed (known : fixedCell q op) (ran : runOp policy s m op = .ok out)
    (typed : Typed.Active p root notes policy q init pc out.slots) : out.ok = true := by
  unfold fixedCell at known
  split at known <;> try contradiction
  rename_i d src i
  obtain ⟨j,v,read,live,effect⟩ := resident_effect ran
  cases Except.ok.inj read
  cases found : resident v i.toNat <;> simp only [found] at effect
  · cases effect
    have h := (typed.physical.slot src).typed _ (source_slot live)
    simp only [Core.Typing.env,Core.Typing.Env.ty,Core.Typing.Env.slot, List.getElem?_toArray] at h
    split at known <;> try contradiction
    all_goals simp_all only [layout,decide_eq_true_eq]
    all_goals cases h
    case' reference item => simp only [layout] at item; cases item
    all_goals simp_all [resident]; omega
  · cases effect; rfl

open FrameOccupancy.Composition in
/-- On refusal the frame is unchanged. Its typed slice bounds therefore
    also apply to the index selected by the preceding length guard. -/
theorem borrowed (prior : Reference.History p policy q init pc s)
    (ins : q.code[pc]? = some (.step op y n)) (ran : runOp policy s m op = .ok out)
    (typed : Typed.Active p root notes policy q init dst out.slots)
    (hit : knownBorrow q (ElementCheck.sites q) pc op) : out.ok := by
  rcases hit with hit | ⟨hit,kind⟩
  · exact ElementCheck.selected prior.toRaw hit ins ran
  unfold sliceCell at kind
  split at kind <;> try contradiction
  rename_i d src idx
  split at kind <;> try contradiction
  rename_i elem shape
  obtain ⟨j,v,_,_,effect⟩ := resident_effect ran
  cases found : resident v j.toNat <;> simp only [found] at effect
  · cases effect
    apply ElementCheck.selected_borrow prior.toRaw hit ins ran
    intro cells lo hi live
    have h := (typed.physical.slot src).typed _ (source_slot live)
    simp only [Core.Typing.env,Core.Typing.Env.ty,Core.Typing.Env.slot,List.getElem?_toArray,shape,layout] at h
    cases h with
    | slice _ bounds => exact bounds.2
  · cases effect; rfl

private theorem castEdge (h : ScalarC.TotalCast op)
    (ran : runOp policy s m (.scalar d (.integer op x y)) = .ok out) : out.ok = true := by
  have fits (w) : op.dst.contains (op.src.decode w) := by
    obtain ⟨lo,hi⟩ := ObjectCodec.decoded op.src w
    simp [IntDomain.contains,Int.le_trans h.2.1 lo,Int.le_trans hi h.2.2]
  cases a : readInteger s x <;> cases b : readInteger s y <;>
    simp [runOp,scalarResult,a,b,IntOp.eval,h.1,fits,bind,Except.bind,pure,Except.pure] at ran
  cases ran; rfl

/-- At the last transition into a source position, one of its
    syntactic predecessors was taken with the actual result flag.
    A proven packed access cannot take its negative edge. -/
theorem visited {first q : CheckedProc} {initial : Slots} (plan : AccessPlan p root q) (cells : CellSites q) (found : p.findProc? root = some first)
    (saved : Provider.Arrival p policy (Staged p) first initial q init)
    (typed : Typed.Active p root notes policy q init pc s)
    (size : init.size = q.decl.slots.length) (path : Reference.History p policy q init pc s) (backed : ∀ i v, readByteView s i = .ok v → v.external) : ¬ excluded plan cells pc := by
  intro never
  cases path with
  | entry => exact never.1 rfl
  | jump _ ins => exact predecessor never ins rfl
  | op prior ins ran =>
    rcases predecessor never ins with ⟨yes,no⟩ | chosen
    case inr =>
      simp only [Option.any] at chosen
      split at chosen <;> try contradiction
      rename_i dst edge
      unfold decided? at edge
      split at edge <;> try contradiction
      · subst_vars
        obtain ⟨x,left,more⟩ := Result.bind_ok ran
        obtain ⟨v,right,done_⟩ := Result.bind_ok more
        cases done_
        have same := Renderer.Words.decided_edge plan.stored prior.toRaw edge left right
        simp [same] at chosen
      · split at edge
        · subst_vars
          cases zeroDivisor (by assumption) ran
          simp_all
        · split at edge <;> try contradiction
          subst_vars
          simp [castEdge (by assumption) ran, ← Option.some.inj edge] at chosen
    rcases no with no | cell | ⟨_,hit⟩ | ⟨kind,pos,fit⟩
    · split at yes <;> simp_all
    · simp [fixed cell ran typed] at yes
    · rw [cells.get.property] at hit
      simp [borrowed prior ins ran typed hit] at yes
    have good := succeeds kind (Renderer.Views.Group.positionOnPath plan found saved (.lift prior) size pos)
      (Renderer.Views.Group.narrowOnPath plan (.lift prior) fit) ran backed
    simp [good] at yes
  | windowRefused prior ins _ =>
    obtain ⟨_,no⟩ := (predecessor never ins).resolve_right (by simp [decided?])
    simp [ensured,fixedCell] at no
  | call prior ins _ _ _ _ =>
    obtain ⟨yes,no⟩ := (predecessor never ins).resolve_right (by simp [decided?])
    rcases no with h | h
    · split at yes <;> simp_all
    · simp [ensured,fixedCell] at h

include cur stack in
/-- An actual visit always names a parsed block in this worker.
    This remains true when the compiler removes an error label. -/
theorem located (site : f.proc.code[pc]? = some ins) :
    ∃ b, C.Objects.Group.lookup f.worker (C.label pc) = some b ∧ Rule root im.all f pc ins b := by
  rcases im.checked f cur.member pc (Typed.Calls.visited cur.typed.position.reached) with
    ⟨_,b,read,found,ok⟩ | ⟨_,plan,cells,never⟩
  · cases Option.some.inj (site.symm.trans read)
    exact ⟨b,found,ok⟩
  · obtain ⟨_,received⟩ := arrival (grant := Staged p) stack
    exact (visited plan cells im.named received cur.typed (shape cur) cur.history (storage (ObjectC.Partition.locations cur.store cur.fields)) never).elim

end ViveProofs.Renderer.Objects.Group
