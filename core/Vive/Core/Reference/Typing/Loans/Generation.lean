-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Preservation
import Vive.Core.Reference.Typing.Loans.Publication

/-! Each direct reference or slice has an initiating operand. The
    descriptor itself occupies a vacant slot, so its live parents
    are available unchanged after publication. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

inductive Makes : Op → Nat → Nat → Option LoanField → Prop
  | place : Makes (.borrow dst src path) dst src path.loanField
  | cell : Makes (.borrowCell dst src index_) dst src none
  | whole : Makes (.object (.reborrow dst src)) dst src none
  | slice : Makes (.openSlice dst src a n) dst src none
  | compact : Makes (.compactLast dst src) dst src none
  | tag (field : i ∈ ids) : Makes (.caseOf src t ids true) i src none

variable {g : Env} {f : Frame} {i j k : Nat} {op : Op}

theorem Direct.makes (d : Direct g op) (kind : readType (g.ty i)) (issue : Issues op i) :
    (∃ j path, Makes op i j path) ∨ ∃ home rows, op = .host (.table i home rows) := by
  cases op <;> try contradiction
  case' object op => cases op <;> try contradiction
  case host op =>
    cases op <;> try contradiction
    cases issue
    exact .inr ⟨_,_,rfl⟩
  all_goals left
  case caseOf src tag ids b =>
    cases b
    · rw [d i issue] at kind
      contradiction
    exact ⟨_,_,.tag issue⟩
  case unpack =>
    rw [d i issue] at kind
    contradiction
  all_goals cases issue; exact ⟨_,_,by constructor⟩

theorem Makes.source (m : Makes op i j path) : writeRoots g op i = some (.exact j path) := by cases m <;> rfl

theorem Makes.live (m : Makes op i j path) (reads : Reads g f op) : Holds f j true := by
  have hit : (.address,j) ∈ (operands op).1 ∨ (.read,j) ∈ (operands op).1 := by
    cases m
    case' place p => obtain ⟨b,fs⟩ := p; cases b
    all_goals operand_facts at ⊢ <;> simp
  obtain ref | read := hit
  · exact (reads.2.1 _ ref).1
  exact (reads.2.1 _ read).1

private theorem no_field {t : Ty} (loan : t.isLoan) : g.projectField t j = none := by
  cases t <;> first | contradiction | rfl

private theorem project_self (loan : (g.ty j).isLoan) (other : ¬readType (g.ty j))
    (ok : g.project j place = some t) : t = g.ty j := by
  have ref : (g.ty j).referent = g.ty j := by
    cases e : g.ty j <;> first | rfl | rw [e] at other; contradiction
  obtain ⟨slot,hit,found⟩ := Option.bind_eq_some.mp ok
  have ty : slot.ty = g.ty j := by simp [Env.ty,Env.slot,hit]
  obtain ⟨_,_,found⟩ := Option.bind_eq_some.mp found
  simp only [ty,ref,ite_self] at found
  cases h : place.fieldsRev.reverse with
  | nil => rw [h] at found; exact (Option.some.inj found).symm
  | cons first tail =>
    rw [h,List.foldlM_cons,no_field loan] at found
    contradiction

private theorem storable (formed : Formed rs params false t) : t.isLoan = false := by cases formed <;> rfl

private theorem variant_read {t : Ty} (h : g.payload t tag true true = some fields) : readType t := by
  unfold Env.payload at h
  cases t <;> first | rfl | contradiction

theorem Makes.kind (m : Makes op i j path) (kind : readType (g.ty i)) (sig : Signature g) (types : HasOperands g op)
    (loan : (g.ty j).isLoan) : readType (g.ty j) := by
  have shape := types.1
  cases m
  case place place =>
    by_cases bad : readType (g.ty j)
    · exact bad
    obtain ⟨t,ok,ty⟩ := Option.map_eq_some.mp shape
    have same := project_self loan bad ok
    have member := Issues.port (show Issues (.borrow i j place) i from rfl)
    have form := (sig.declared (types.2.1 _ member)).1
    rw [←ty,same] at form
    rw [storable form] at loan
    contradiction
  case whole =>
    obtain ⟨window,_⟩ | ⟨span,_⟩ | ⟨_,_,src⟩ := Ty.whole_types shape
    · rw [read_window kind] at window; contradiction
    · rw [span] at kind; contradiction
    · cases h : g.ty j <;> rw [h] at src loan <;> first | contradiction | rfl
  case tag => exact variant_read shape.2
  all_goals
    have root := shape.1
    cases h : g.ty j <;> rw [h] at root loan <;> first | contradiction | rfl

theorem Makes.retained (m : Makes op i j path) (rule : Rule g f op) (d : Direct g op)
    (ran : runOp policy s mem op = .ok out) : Retains g s out.slots [j] := by
  intro k hit read
  cases List.mem_singleton.mp hit
  have held := m.live rule.reads
  have free : ¬Changes op j := by
    rintro (issue | bad)
    · have empty := (rule.creation d.independent read issue).2
      obtain ⟨_,at_,ok⟩ := held
      cases Option.some.inj (empty.symm.trans at_)
      contradiction
    cases m <;> simp [Captures,Closes] at bad
  simp only [CallInventory.value_eq_join,physical j (rule.keeps read ran free) ran]

private theorem unpartitioned (normal : partitioned g op = false) : takeState g f op = .vacant := by
  have empty : retainedPartition g op = none := by
    unfold retainedPartition
    split <;> first | rfl | simp [normal,guard]
  rw [takeState,empty]

theorem Rule.published (rule : Rule g f op) (normal : Independent g op)
    (kind : readType (g.ty i)) (issue : Issues op i) (src : writeRoots g op i = some root)
    (post : parents (result g f op true) i ≠ []) :
    parents (result g f op true) i = ((g.roots i).getD root).roots := by
  obtain kept | ⟨v,found,edit⟩ := result_at g f op true i
  · simp [parents,kept,(rule.creation normal kind issue).2,SlotState.parents] at post
  cases edit with
  | called | cleanup => contradiction
  | clear => simp [parents,found,SlotState.parents] at post
  | take =>
    have clear : takeState g f op = .vacant := unpartitioned (normal kind (.inl issue))
    simp [parents,found,clear,SlotState.parents] at post
  | write =>
    unfold parents
    rw [found]
    exact write_parents kind src

end Vive.Core.Reference.Typed.Loans
