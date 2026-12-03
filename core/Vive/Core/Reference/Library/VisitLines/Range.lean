-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Scanner

/-! Every requested range is a contiguous LF-free part
    of the original payload, followed by its delimiter
    or the end. Its start equals the combined widths
    of exactly the preceding lines. -/
namespace Vive.Core.Reference.Library.VisitLines

variable {w : Window}

def Source (start : Nat) (data : Bytes) (w : Window) :=
  ∃ pre line rest : Bytes, data = pre ++ line ++ (if w.terminated then lf :: rest else []) ∧
    w.first = start+pre.length ∧ w.count = line.length ∧ lf ∉ line ∧ (w.terminated = false → line ≠ [])

theorem Partition.range (p : Partition start data parts) (h : w ∈ parts) : Source start data w := by
  induction p with
  | empty => simp at h
  | @final line offset ne plain =>
    have eq := List.mem_singleton.mp h
    subst w
    exact ⟨[],_,[],by simp,rfl,rfl,plain,fun _ => ne⟩
  | @next before i tail xs plain split_ ih =>
    rcases List.mem_cons.mp h with now|next
    · subst w
      exact ⟨[],before,tail,by simp,rfl,rfl,plain,by simp⟩
    obtain ⟨pre,a,rest,data,pos,len,found,final⟩ := ih next
    exact ⟨before ++ lf :: pre,a,rest,by rw [data]; simp [List.append_assoc],by simp [pos]; omega,len,found,final⟩

theorem Source.fit (h : Source start data w) : start ≤ w.first ∧ w.first+w.width ≤ start+data.length := by
  obtain ⟨pre,line,rest,rfl,pos,len,_⟩ := h
  simp only [List.length_append,Window.width,pos,len]
  cases w.terminated <;> simp <;> omega

theorem Source.plain (h : Source start data w) : lf ∉ ((data.drop (w.first-start)).take w.count) := by
  obtain ⟨pre,line,rest,rfl,pos,len,ok,_⟩ := h
  simpa [pos,len,List.append_assoc,Nat.add_sub_cancel_left] using ok

theorem Source.after (h : Source 0 data w) :
    data[w.first+w.count]? = (if w.terminated then some lf else none) := by
  obtain ⟨pre,line,rest,rfl,pos,len,_,_⟩ := h
  simp only [pos,len,Nat.zero_add,←List.length_append]
  cases w.terminated <;> simp [Nat.add_sub_cancel_left]

theorem Partition.position (p : Partition start data parts) (idx : parts[k]? = some w) :
    w.first = start + ((parts.take k).map Window.width).sum := by
  induction p generalizing k with
  | empty => simp at idx
  | final =>
    cases k <;> simp at idx
    cases idx; simp
  | next _ _ ih =>
    cases k with
    | zero => simp at idx; cases idx; simp
    | succ k =>
      have pos := ih (k := k) idx
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons,Window.width,↓reduceIte]
      omega

theorem Window.extent (h : w ∈ windows bytes) (n : bytes.length = parent.length) :
    (w.view parent).region = parent.region ∧ parent.start ≤ (w.view parent).start ∧
      (w.view parent).start+(w.view parent).length ≤ parent.start+parent.length := by
  have bound := ((split bytes).range h).fit
  unfold width at bound
  simp only [view]
  exact ⟨True.intro,by omega,by omega⟩

end Vive.Core.Reference.Library.VisitLines
