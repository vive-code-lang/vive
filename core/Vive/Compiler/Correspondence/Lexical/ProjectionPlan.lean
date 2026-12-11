-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Supply
import Vive.Compiler.Correspondence.Lexical.Publication
import Vive.Core.Reference.Preparation

/-! Describe the argument at each position of a windowed call. A
    direct argument supplies its original value. A byte window
    supplies the precise child of its parent and two evaluated operands. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Borrowed (Actual Actuals)
namespace Windows

def plain (ws : List CallWindow) (j : Nat) := ∀ w ∈ ws, w.position ≠ j
instance : Decidable (plain ws j) := by unfold plain; infer_instance

def tie (s : Slots) (ws : List CallWindow) (j i : Nat) (a : Actual) :=
  (plain ws j → s[i]? = some (some a.encode)) ∧
  ∀ w ∈ ws, w.position = j → ∃ parent child, readByteView s i = .ok parent ∧
    WindowSlice s w parent child ∧ a = .view (.bytes child)

theorem direct (missing : plain ws j) (hv : s[i]? = some (some a.encode)) : tie s ws j i a :=
  ⟨fun _ => hv,fun w h ok => (missing w h ok).elim⟩

theorem window {w : CallWindow} (member : w ∈ ws) (pos : w.position = j)
    (only : ∀ q ∈ ws, q.position = j → q = w)
    (read : readByteView s i = .ok parent) (slice : WindowSlice s w parent child) :
    tie s ws j i (.view (.bytes child)) :=
  ⟨fun plain => (plain w member pos).elim,fun q h seen => by rw [only q h seen]; exact ⟨_,_,read,slice,rfl⟩⟩

structure Chain (s : Slots) (ws : List CallWindow) (offset : Nat) (ins : List Nat) (xs : Actuals) : Prop where
  size : ins.length = xs.length
  item : ∀ j i, ins[j]? = some i → ∃ a, xs[j]? = some a ∧ tie s ws (offset+j) i a

theorem Chain.nil : Chain s ws k [] [] := ⟨rfl,by simp⟩

theorem Chain.cons (head : tie s ws k i x) (tail : Chain s ws (k+1) ins xs) : Chain s ws k (i::ins) (x::xs) :=
  ⟨by simp [tail.size],by
    rintro (_|j) n hit
    · cases hit; exact ⟨_,rfl,head⟩
    · simpa only [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using tail.item j n hit⟩

def shapes (windows : List CallWindow) (width : Nat) :=
  (windows.map (·.position)).Nodup ∧ ∀ w ∈ windows, w.position < width
instance : Decidable (shapes ws n) := by unfold shapes; infer_instance

private theorem arguments {s : Slots} (p : Chain s ws 0 ins xs) (ok : shapes ws ins.length) (w : CallWindow) (hit : w ∈ ws) :
    ∃ v a b, readByteView s (ins++outs)[w.position]! = .ok v ∧
      readArg s w.start = .ok a ∧ readArg s w.count = .ok b ∧ a.toNat+b.toNat ≤ v.length := by
  have in_ := ok.2 w hit
  obtain ⟨_,_,tie_⟩ := p.item _ _ (List.getElem?_eq_getElem in_)
  obtain ⟨parent,child,read,⟨i,n,start,count,slice⟩,_⟩ := tie_.2 w hit (by simp)
  refine ⟨parent,i,n,?_,start,count,?_⟩
  · simpa [List.getElem!_eq_getElem?_getD,List.getElem?_append_left in_,in_] using read
  · unfold ByteView.window at slice; split at slice <;> first | contradiction | omega

theorem projects {args : List Nat} {s : Slots} (ok : shapes ws args.length)
    (all : ∀ w ∈ ws, ∃ v a b, readByteView s args[w.position]! = .ok v ∧
      readArg s w.start = .ok a ∧ readArg s w.count = .ok b ∧ a.toNat+b.toNat ≤ v.length) :
    ∃ actual kept, prepareCall s args ws = .ok (some (actual,kept)) ∧
      ∀ w ∈ ws, ∃ v child, s[args[w.position]!]! = some (.byteView v) ∧
        actual[w.position]! = some (.byteView child) ∧ WindowSlice s w v child := by
  obtain ⟨as,ps,ran⟩ := prepare_fits ws all
  rcases prepare_exact ws (preparedInputs ran ok.2) ok.1 with failed|e
  · rw [ran] at failed; cases failed
  · exact e

theorem Chain.prepare {s : Slots} (p : Chain s ws 0 ins xs) (ok : shapes ws ins.length) :
    ∃ actual kept, prepareCall s (ins++outs) ws = .ok (some (actual,kept)) ∧
      ∀ w ∈ ws, ∃ v child, s[(ins++outs)[w.position]!]! = some (.byteView v) ∧
        actual[w.position]! = some (.byteView child) ∧ WindowSlice s w v child := by
  apply projects ⟨ok.1,fun w h => by have := ok.2 w h; simp; omega⟩
  exact arguments p ok

theorem child_unique (a : WindowSlice s w v x) (b : WindowSlice s w v y) : x = y := by
  obtain ⟨i,n,ri,rn,win⟩ := a
  obtain ⟨j,k,rj,rk,win'⟩ := b
  cases Except.ok.inj (ri.symm.trans rj)
  cases Except.ok.inj (rn.symm.trans rk)
  exact Option.some.inj (win.symm.trans win')

theorem occupied {s : Slots} {i : Nat} (h : s[i]? = some v) : s[i]! = v := by
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h]

theorem alive {s : Slots} {i : Nat} (h : s[i]! = some v) : s[i]? = some (some v) := by
  cases h' : s[i]? <;> simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h'] at h
  rw [h]

theorem tie.prepared {ins : List Nat} {i j : Nat} (key : ins[j]? = some i) (h : tie s ws j i a)
    (ran : prepareCall s ins ws = .ok (some (actual,parents)))
    (narrow : ∀ w ∈ ws, ∃ v child, s[ins[w.position]!]! = some (.byteView v) ∧
        actual[w.position]! = some (.byteView child) ∧ WindowSlice s w v child) :
    actual[j]? = some (some a.encode) := by
  by_cases direct : plain ws j
  · rw [(prepare_plain ran direct).1,List.getElem?_toArray,List.getElem?_map,key]
    exact congrArg some (occupied (h.1 direct))
  simp [plain] at direct
  obtain ⟨w,mem,eq⟩ := direct
  obtain ⟨p,c,read,slice,rfl⟩ := h.2 w mem eq
  obtain ⟨p',c',parent,child,window_⟩ := narrow w mem
  have root : ins[w.position]! = i := by simp [List.getElem!_eq_getElem?_getD,eq,key]
  rw [root,readByteView_iff.mp read] at parent
  cases Value.byteView.inj (Option.some.inj parent)
  cases child_unique slice window_
  rw [eq] at child
  exact alive child

end Windows

end Vive.Compiler.Correspondence.Lexical
