-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Explore

/-! Inspect a finite prefix of the packet bound to a lexical name. The
    cases account for absent or shorter packets and arbitrary tails.
    Inputs name the actual observed words by their original positions. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Symbolic
def lane (xs : Packet) (i : Nat) := xs[i]?.getD 0

def fromIndex (start count : Nat) (more : PacketForm) : PacketForm :=
  match count with
  | 0 => more
  | n+1 => .cons (some (.input start)) (fromIndex (start+1) n more)

private theorem readAll {ws : Packet} (match_ : ∀ i x, ws[i]? = some x → v (start+i) = x)
    (rest : PacketForm.Fits v p tail) : PacketForm.Fits v (fromIndex start ws.length p) (ws++tail) := by
  induction ws generalizing start with
  | nil => exact rest
  | cons x xs ih =>
    refine .cons (Word.term (e := .input start) (match_ 0 x rfl)) (ih (fun i x h => ?_))
    simpa only [Nat.add_assoc,Nat.add_comm 1] using match_ (i+1) x h

def prefixes (n : Nat) := fromIndex 0 n .any :: (List.range n).map (fromIndex 0 · .nil)

theorem offered (words : Packet) (n : Nat) : ∃ p ∈ prefixes n, PacketForm.Fits (lane words) p words := by
  by_cases long : n ≤ words.length
  · refine ⟨_,.head _,?_⟩
    have sizes : (words.take n).length = n := by rw [List.length_take,Nat.min_eq_left long]
    have run : PacketForm.Fits (lane words) (fromIndex 0 (words.take n).length .any) (words.take n ++ words.drop n) :=
      readAll (by
        intro i x h
        have bound : i < n := by rw [←sizes]; exact (List.getElem?_eq_some_iff.mp h).1
        rw [lane,Nat.zero_add,←List.getElem?_take_of_lt bound,h]
        rfl) .any
    simpa [sizes] using run
  · refine ⟨fromIndex 0 words.length .nil,List.Mem.tail _ (List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩),?_⟩
    have := readAll (ws := words) (start := 0) (v := lane words) (by intro i x hit; simp [lane,hit]) .nil
    simpa using this

def input (key : Binding) (p : PacketForm) : Environment := Environment.add (fun _ => .any) key p

def fetch (s : Scope) (k : Binding) : Packet := (s.lookup k).getD []

private theorem initial (h : PacketForm.Fits v p (fetch s key)) : Fits v (input key p) s := by
  intro k xs hit
  by_cases eq : k = key
  · subst k; simpa [input,Environment.add,fetch,hit] using h
  · simp only [input,Environment.add,eq,if_false]; exact .any

def outcomes (expr : Scalar) (key : Binding) (width : Nat) :=
  (prefixes width).flatMap fun p => (explore (input key p) expr).cases_

theorem observed {expr : Scalar} (h : (expr.value s).Run tr (some xs)) (key : Binding) (width : Nat) :
    Possible (lane (fetch s key)) (outcomes expr key width) (fun p => p.Fits (lane (fetch s key)) xs) := by
  obtain ⟨p,included,match_⟩ := offered (fetch s key) width
  obtain ⟨cs,form,used,holds,ok⟩ := (explore (input key p) expr).covers (initial match_) h
  exact ⟨cs,form,List.mem_flatMap.mpr ⟨p,included,used⟩,holds,ok⟩

end Symbolic

end Termination

end Vive.Compiler.Correspondence.Lexical
