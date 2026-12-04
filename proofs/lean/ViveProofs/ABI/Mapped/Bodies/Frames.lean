-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Values
import ViveProofs.ABI.Mapped.Representation

namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference
open Vive.C.Mapped
open Vive.C.Mapped.Body (Space Datum Cells)

def Holds (schema : Schema) (space : Space) (mem : Memory) (r : Row) (c : Cells) (s : Slots) :=
  ∀ {i ty}, (i,ty) ∈ r → Rep schema space mem ty (c i) s[i]?.join

namespace Holds
variable {schema : Schema} {space : Space} {mem : Memory} {r : Row} {c : Cells} {s : Slots}
variable (h : Holds schema space mem r c s)
include h

theorem get (mem_ : (i,ty) ∈ r) :
    ∃ x y, c i = some x ∧ liveAt s i = .ok y ∧ Rep schema space mem ty (some x) (some y) := by
  have rep := h mem_
  obtain ⟨x,y,hx,hy⟩ := rep.present
  rw [hx,hy] at rep
  exact ⟨x,y,hx,by rw [liveAt,hy],rep⟩

theorem restrict (sub : rr ⊆ r) : Holds schema space mem rr c s :=
  fun {_ _} mem_ => h (sub mem_)

theorem word (known : hasWord r arg) :
    ∃ n, Body.value c arg = some (.word n) ∧ readArg s arg = .ok n := by
  cases arg with
  | lit n => exact ⟨n,rfl,rfl⟩
  | reg i =>
    obtain ⟨_,_,phys,seen,rep⟩ := h.get known
    cases rep
    exact ⟨_,phys,by simp [readArg,seen,bind,Except.bind,pure,Except.pure]⟩

theorem wordAt (known : hasWord r arg) :
    ∃ n, Body.word c arg = some n ∧ readArg s arg = .ok n := by
  obtain ⟨n,load,eq⟩ := h.word known
  exact ⟨n,by simp [Body.word,load],eq⟩

theorem boolean (known : (i,.flag) ∈ r) :
    ∃ b, Body.boolean c i = some b ∧ readArg s (.reg i) = .ok (truth b) := by
  obtain ⟨_,_,phys,seen,rep⟩ := h.get known
  cases rep with
  | @flag b => exact ⟨b,by simp [Body.boolean,phys],by simp [readArg,seen,bind,Except.bind,pure,Except.pure]⟩

theorem extent (have_ : (i,t) ∈ r) (len : hasLength t) :
    ∃ n, (c i).bind Datum.length = some n ∧ readLength s i = .ok n.toNat := by
  obtain ⟨_,_,phys,seen,rep⟩ := h.get have_
  cases rep <;> try contradiction
  case vector b fit =>
    exact ⟨b.storage.len.toUInt64,by simp [phys,Datum.length],
      by simp [readLength,seen,fit.length,bind,Except.bind,pure,Except.pure]⟩
  case fullOwner id words fit =>
    exact ⟨words.size.toUInt64,by simp [phys,Datum.length],
      by simp [readLength,seen,fit,bind,Except.bind,pure,Except.pure]⟩
  case text data v b valid size _ _ =>
    exact ⟨v.count,by simp [phys,Datum.length],by simp [readLength,seen,← size,bind,Except.bind,pure,Except.pure]⟩
  case sequence ty e first stop v cells _ _ size _ _ =>
    exact ⟨v.count,by simp [phys,Datum.length],by simp [readLength,seen,← size,bind,Except.bind,pure,Except.pure]; omega⟩

theorem overwrite (idx : i < s.size) (rep : Rep schema space mem ty (some x) (some y)) :
    Holds schema space mem (emit r i ty) (Body.put c i x) (s.set! i (some y)) := by
  intro j t known
  rw [emit,List.mem_cons] at known
  rcases known with eq|other
  · cases eq
    simpa [Body.put,Array.set!_eq_setIfInBounds,idx] using rep
  · obtain ⟨prior,ne⟩ := List.mem_filter.mp other
    have diff : j ≠ i := by simpa using ne
    simpa [Body.put,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne diff.symm,diff] using h prior

theorem lost (v : Option Value) :
    Holds schema space mem (erase r i) c (s.set! i v) := by
  intro j t known
  obtain ⟨prior,ne⟩ := List.mem_filter.mp known
  have diff : j ≠ i := by simpa using ne
  simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne diff.symm] using h prior

end Holds
end ViveProofs.ABI.Mapped.Bodies
