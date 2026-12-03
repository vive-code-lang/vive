-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts.Propagation

/-! Offering a batch of inferred types. Existing facts survive
    exactly. Each new assignment is one of the offered jobs and
    is placed on the worklist. Every offered key has a fact. -/
namespace ViveProofs.CoreSyntax.Layouts.Inference
open Vive.Frontend.Layouts (SlotId Facts Job Pending)
open Std

def Known (facts : Facts) (job : Job) := facts[job.1]? = some job.2

def Present (facts : Facts) (key : SlotId) := ∃ ty, Known facts (key,ty)

theorem contains_iff (f : Facts) (key : SlotId) : f.contains key ↔ Present f key := by
  simp only [HashMap.contains_eq_isSome_getElem?,Option.isSome_iff_exists,Present,Known]

theorem Known.present (k : Known f job) : Present f job.1 := ⟨job.2,k⟩

def Extends (a b : Facts) := ∀ j, Known a j → Known b j

theorem Extends.present (h : Extends a b) (p : Present a key) : Present b key := by
  obtain ⟨t,known⟩ := p
  exact ⟨t,h _ known⟩

structure Change (allow : Job → Prop) (a b : Pending) : Prop where
  keeps : Extends a.facts b.facts
  pending : ∀ j ∈ a.work, j ∈ b.work
  backed : ∀ j ∈ b.work, j ∈ a.work ∨ Known b.facts j
  added : ∀ j, Known b.facts j → Known a.facts j ∨ allow j ∧ j ∈ b.work
  covers : ∀ j, allow j → Present b.facts j.1

namespace Change

theorem idle (done_ : ∀ j, allow j → Present q.facts j.1) : Change allow q q :=
  ⟨fun _ h => h,fun _ h => h,fun _ h => .inl h,fun _ h => .inl h,done_⟩

theorem equiv (h : Change p a b) (alt : ∀ job, q job ↔ p job) : Change q a b :=
  ⟨h.keeps,h.pending,h.backed,fun j k => (h.added j k).imp_right (fun ⟨p,q⟩ => ⟨(alt _).mpr p,q⟩),
   fun j e => h.covers j ((alt j).mp e)⟩

theorem seq (h : Change p a b) (g : Change q b c) : Change (fun j => p j ∨ q j) a c := by
  refine ⟨fun j x => g.keeps j (h.keeps j x),fun j x => g.pending j (h.pending j x),?_,?_,?_⟩
  · intro j seen
    rcases g.backed j seen with old | ready
    · exact (h.backed j old).imp_right (g.keeps j)
    · exact .inr ready
  · intro j known
    rcases g.added j known with old | ⟨new,mem⟩
    · exact (h.added j old).imp_right (fun ⟨fresh,queued⟩ => ⟨.inl fresh,g.pending j queued⟩)
    · exact .inr ⟨.inr new,mem⟩
  · rintro j (here | next)
    · exact g.keeps.present (h.covers j here)
    · exact g.covers j next

end Change

private theorem fresh (absent : (f : Facts).contains key ≠ true) :
    Known (f.insert key ty) job ↔ Known f job ∨ job = (key,ty) := by
  have none_ : f[key]? = none := by simpa [HashMap.contains_eq_isSome_getElem?] using absent
  obtain ⟨id,t⟩ := job
  unfold Known
  rw [HashMap.getElem?_insert]
  by_cases same : id = key
  · subst id; simp [none_,eq_comm]
  · simp [same,Ne.symm same]

theorem one (q : Pending) (key : SlotId) (ty : String) : Change (· = (key,ty)) q (q.add ty key) := by
  unfold Pending.add
  split
  · rename_i ready
    exact .idle (fun j eq => eq ▸ (contains_iff _ _).mp ready)
  · rename_i missing
    have self : Known (q.facts.insert key ty) (key,ty) := (fresh missing).mpr (.inr rfl)
    refine ⟨fun j h => (fresh missing).mpr (.inl h),fun j h => List.mem_cons_of_mem _ h,?_,?_,?_⟩
    · intro j m
      rcases List.mem_cons.mp m with rfl | old
      · exact .inr self
      · exact .inl old
    · intro j hit
      rcases (fresh missing).mp hit with old | rfl
      · exact .inl old
      · exact .inr ⟨rfl,List.mem_cons_self⟩
    · rintro j rfl; exact self.present

def Offered (keys : List SlotId) (ty : String) (job : Job) := job.1 ∈ keys ∧ job.2 = ty

theorem many (q : Pending) (keys : List SlotId) (ty : String) : Change (Offered keys ty) q (q.offer keys ty) := by
  induction keys generalizing q with
  | nil => exact .idle (by simp [Offered])
  | cons key rest ih =>
    refine ((one q key ty).seq (ih _)).equiv ?_
    rintro ⟨id,t⟩
    simp [Offered,or_and_right]

end ViveProofs.CoreSyntax.Layouts.Inference
