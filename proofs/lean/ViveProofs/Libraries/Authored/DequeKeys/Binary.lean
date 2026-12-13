-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Visit
import ViveProofs.Libraries.Authored.DequeKeys.Bounds.Run
import ViveProofs.Libraries.Authored.DequeKeys.Member

/-! The same declared comparison supplies the lower bound and the
    final match test. Lookup lends the resident at the logical index. -/
namespace ViveProofs.Libraries.Authored.DequeKeys.Binary
open Vive.Core Reference Library IndexedSort

def code (lower get compare : String) : List Instr :=
  [.step (.call lower [] [0,1,2] []) 1 9,
   .step (.call get [] [0,2,4] []) 2 7,
   .step (.set 3 (.lit 1)) 3 3,
   .step (.call compare [] [4,1,3] []) 4 4,
   .step (.select .eq 3 (.reg 3) (.lit 1) (.lit 1) (.lit 0)) 5 5,
   .step (.drop 4) 6 6,.ret true,
   .step (.set 3 (.lit 0)) 8 8,.ret true,.ret false]

structure Worker (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  lower : Target p
  bound : Bounds.Named .lower rs p lower.proc ty
  get : Target p
  reader : Adapter.Implementation Collection.Ring.Request.lookup p get.proc
  body : Body q (code lower.name get.name bound.worker.helper.name) 1

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Worker rs p q ty) := do
  let lower ← target p q 0
  let bound ← Bounds.named? .lower rs p lower.proc ty
  let get ← target p q 1
  let reader ← Collection.Ring.lookup? p get.proc
  let body ← body? q (code lower.name get.name bound.worker.helper.name) 1
  return ⟨lower,bound,get,reader,body.down⟩

def args (r : Query k) (pos found : Option Value) := #[ref r.ring.value,ref r.needle,pos,found]
abbrev Answer (r : Query k) := Slices.Bounds.Match k r.ring.at_ r.ring.len r.needle

theorem Answer.member_iff {r : Query k} (h : Answer r pos b) (sorted : Sorted k.order r.ring.at_ r.ring.len) :
    b = true ↔ Member.found r := by
  rw [Slices.Bounds.Match.member_iff h sorted]
  constructor
  · rintro ⟨i,lo,eq⟩; exact ⟨i,lo,(StructuralKeys.Plan.stream_iff (r.all i lo) r.ready).mpr eq⟩
  · rintro ⟨i,lo,eq⟩; exact ⟨i,lo,(StructuralKeys.Plan.stream_iff (r.all i lo) r.ready).mp eq⟩

def post (r : Query k) : Post := fun ok out m =>
  ∃ i b, ok = true ∧ out = args r (reg i) (word (StructuralKeys.bit b)) ∧ m = r.mem ∧ Answer r i b

private def request (r : Query k) (i : Nat) := {r.toRequest with index:=i.toUInt64}

private theorem lookup (r : Query k) (h : i ≤ r.ring.len) :
    (request r i).lookup =
      ⟨#[ref r.ring.value,reg i,none],r.mem,r.policy,0,decide (i < r.ring.len),
       #[ref r.ring.value,reg i,if i < r.ring.len then ref (r.ring.at_ i) else none],r.mem⟩ := by
  have ix : (request r i).at_ = i := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h r.valid.fits.2.2)
  unfold Collection.Ring.Request.lookup
  rw [ix]
  by_cases inside : i < r.ring.len <;> simp only [request,Collection.Ring.Request.len,inside,↓reduceIte] <;> rfl

theorem run (g : Worker rs p q ty) (r : Query g.bound.worker.key) :
    Produces p r.policy (Machine.frame q (args r none none)) r.mem (post r) := by
  let b := g.body
  let s := (Bank.empty.set 0 (ref r.ring.value)).set 1 (ref r.needle)
  refine Produces.start b (s:=s) (n:=5) ?_ rfl
  obtain ⟨_,i,ran,answer⟩ := Bounds.Named.run .lower g.bound r
  refine At.call g.lower (b.site 0) (·.set 2 (reg i)) ran rfl (restore_set rfl) ?_
  have get := g.reader.executes (request r i)
  rw [lookup r answer.limit] at get
  by_cases inside : i < r.ring.len
  · rw [if_pos inside,decide_eq_true inside] at get
    let v := r.ring.at_ i
    refine At.call g.get (b.site 1) (·.set 4 (ref v)) get rfl (restore_set rfl) ?_
    refine At.set (b.site 2) 1 rfl ?_
    refine g.bound.worker.invoke (b.site 3) (r.all _ inside) r.ready rfl (fun _ => rfl) ?_
    intro t rank
    refine At.selectEq (b.site 4) t 1 0 rfl rfl rfl ?_ ?_
    · intro eq
      have same := rank.tied.mp eq
      refine Resident.dropRef (b.site 5) v rfl ?_
      exact At.finish (b.site 6) (args r (reg i) (word 1)) rfl ⟨i,true,rfl,rfl,rfl,answer,by simp [inside,same]⟩
    · intro diff
      have no := mt rank.tied.mpr diff
      refine Resident.dropRef (b.site 5) v rfl ?_
      exact At.finish (b.site 6) (args r (reg i) (word 0)) rfl ⟨i,false,rfl,rfl,rfl,answer,by simp [no]⟩
  · rw [if_neg inside,decide_eq_false inside] at get
    refine At.call g.get (b.site 1) (·.set 4 none) get rfl (restore_set rfl) ?_
    refine At.set (b.site 7) 0 rfl ?_
    exact At.finish (b.site 8) (args r (reg i) (word 0)) rfl ⟨i,false,rfl,rfl,rfl,answer,by simp [inside]⟩

end ViveProofs.Libraries.Authored.DequeKeys.Binary
