-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.KeyRequests.Bounds
import ViveProofs.Cost.Inline.Checked

/-! A checked declaration inventory excludes every structural-key cycle. Successful operand reads and concrete demanded types suffice for dependency discovery. -/
namespace ViveProofs.Cost.KeyRequests

open Vive.Core KeyLower KeyLower.Requests Result

private theorem wrapper (r : Recipe rs x [child]) (s : Accessible rs child) : Accessible rs x := by
  refine .intro _ ?_
  rintro y ⟨ks,found,m⟩
  rw [r.lookup,Except.ok.injEq] at found
  rw [←found] at m
  rw [List.mem_singleton.mp m]
  exact s

theorem accessible (h : Inline.Sized rs t) (kind : Keys.Kind) : Accessible rs (kind,t) := by
  induction h generalizing kind with
  | intro t _ ih =>
    have direct (k) (op : Primitive k) : Accessible rs (k,t) := by
      refine .intro _ ?_
      rintro child ⟨xs,found,member⟩
      cases recipe found with
      | borrowed read => rw [op.1] at read;cases read
      | fold => exact (op.2 rfl).elim
      | scalar _ _ => cases member
      | record _ decl =>
        obtain ⟨f,m,rfl⟩ := List.mem_map.mp member
        apply ih f.ty ?_ k
        simp only [Inline.stored,findDecl?_eq,decl]
        exact List.mem_map_of_mem (contained m)
    have fold := direct .foldRef ⟨rfl,by simp⟩
    have hash := wrapper .fold fold
    have cmp := direct .compareRef ⟨rfl,by simp⟩
    have eq := direct .equalRef ⟨rfl,by simp⟩
    cases kind
    · exact wrapper (.borrowed rfl) hash
    · exact fold
    · exact hash
    · exact wrapper (.borrowed rfl) eq
    · exact wrapper (.borrowed rfl) cmp
    · exact cmp
    · exact eq

theorem cycle_free (rs : Inline.Layouts records) (initial : List Key) :
    ¬ Vive.Analysis.Postorder.Cycle initial (dependencies records) := by
  rintro ⟨⟨k,t⟩,_,c⟩
  exact (accessible (rs t) k).acyclic c

def Ready (p : Checked) (all : List ProcInstance) :=
  (∀ e ∈ all.flatMap (events p), e.isOk) ∧ ∀ k, Demand p all k → Concrete p.records k.2

theorem layouts_iff (ok : Typing.Nominals.Admitted p.records) (headers : Inline.Layouts p.records) :
    (∃ out, requests p all = .ok out) ↔ Ready p all := by
  rw [admits_iff ok]
  refine ⟨fun h=>⟨h.1,h.2.1⟩,fun r=>⟨r.1,r.2,?_⟩⟩
  rintro ⟨k,t⟩ _ path
  exact (accessible (headers t) k).acyclic path

theorem checked_iff (ok : check raw = .ok p) : (∃ out, requests p all = .ok out) ↔ Ready p all :=
  layouts_iff (check_nominals ok) (Inline.checked ok)

theorem rechecked_iff {img : ConcreteImage} (ok : img.recheck = .ok p) : (∃ out, requests p all = .ok out) ↔ Ready p all :=
  layouts_iff (img.recheck_nominals ok) (Inline.rechecked ok)

end ViveProofs.Cost.KeyRequests
