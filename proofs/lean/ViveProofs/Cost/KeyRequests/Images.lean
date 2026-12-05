-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.KeyRequests.Bounds
import ViveProofs.Diagnostics.Clone.Image
import ViveProofs.Diagnostics.KeySources.Library

/-! Every key demanded by the selected source graph identifies its generated worker in the actual program passed to rechecking, in dependency order. -/
namespace ViveProofs.Cost.KeyRequests

open Vive.Core KeyLower KeyLower.Requests Result

open Diagnostics

private theorem position {keys : List Key} (mem : x ∈ keys) : keys[keys.idxOf x]? = some x := by
  induction keys with
  | nil => cases mem
  | cons a xs ih =>
    by_cases h : a = x
    · subst a; simp
    have hit : x ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
    simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr h] using ih hit

private theorem declaration {n : Nat} (listing : KeySources.Ordered lib rs name aux keys workers) (h : keys[n]? = some k) :
    ∃ proc, workers[n]? = some proc ∧ KeySources.Derived lib rs name aux k proc := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp h
  have valid : n < workers.length := by rw [listing.size]; exact hi
  have row := getElem?_pos workers n valid
  obtain ⟨_,same,derived⟩ := listing.item row
  cases Option.some.inj (same.symm.trans h)
  exact ⟨_,row,derived⟩

private theorem shape (built : ConcreteImage.build p entry all keys layout = .ok img) :
    img.named.length = all.length ∧ img.keyName = keySymbol entry := by
  obtain ⟨_,_,built⟩ := bind_ok built
  obtain ⟨_,_,built⟩ := bind_ok built
  cases built
  exact ⟨List.length_mapIdx,rfl⟩

/-- Replanning a subset of the workers preserves key names whenever
    the two entries use the same generated namespace. -/
theorem names_agree (a : ConcreteImage.build p root all keys layout = .ok full)
    (b : ConcreteImage.build q entry selected needed mode = .ok part)
    (same : freshPrefix root = freshPrefix entry) : full.keyName = part.keyName := by
  simp only [(shape a).2,(shape b).2,keySymbol,same]

def Emitted (p : Checked) (entry : String) (img : ConcreteImage) (pc : Nat) (k : Key) :=
  ∃ library, Vive.Frontend.fromFiles KeySources.files = .ok library ∧
    ∃ worker, img.program.procs[pc]? = some worker ∧ worker.name = img.keyName k.1 k.2 ∧
      KeySources.Derived (Keys.recipes library.program) p.records img.keyName (helperSymbol entry) k worker

/-- Every structurally demanded worker has its exact position after
    the selected instances. A dependency therefore occurs at a smaller
    declaration index than the worker that uses it. -/
theorem image (requests_ : requests p all = .ok keys) (built : ConcreteImage.build p entry all keys layout = .ok img)
    (use_ : Demand p all k) : Emitted p entry img (all.length + keys.idxOf k) k := by
  have mem := ((receipt requests_).exact_ k).mpr use_
  obtain ⟨copies,generated,rows,ids,lib⟩ := Diagnostics.Clone.image built
  have size_ := ids.1.trans (shape built).1
  rcases KeySources.generated lib with ⟨rfl,_⟩|⟨library,found,workers,_,ord,rfl⟩
  · cases mem
  obtain ⟨d,pick,role⟩ := declaration ord (position mem)
  refine ⟨_,found,d,?_,role.name,role⟩
  rw [rows,←size_,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by rw [ord.size]; exact List.idxOf_lt_length mem)]
  exact pick

theorem dependency (requests_ : requests p all = .ok keys)
    (built : ConcreteImage.build p entry all keys layout = .ok img)
    (use_ : Demand p all key) (recipe_ : Recipe p.records key children) (mem : k ∈ children) :
    ∃ i j, i < j ∧ Emitted p entry img i k ∧ Emitted p entry img j key := by
  have ok := receipt requests_
  have earlier := (ok.order key ((ok.exact_ key).mpr use_) children recipe_ k mem).2
  exact ⟨_,_,Nat.add_lt_add_left earlier _,image requests_ built (.child use_ recipe_ mem),image requests_ built use_⟩

end ViveProofs.Cost.KeyRequests
