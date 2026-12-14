-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Prefix.Scratch

/-! Stop after the first remaining update or a return. A
    guarded miss does not load a byte. For an unguarded read
    keep the ordinary worker's definedness obligation. -/
namespace ViveProofs.Renderer.Views.Prefix
open Vive C.Views C.Views.Prefix
open Paint (slot)
variable {p : Plan} {a : Shape w p} {s t : Slots} {d : Descriptor} {m : Heap} {i hi z : UInt64}

abbrev ticks (p : Plan) := if p.start = .carry then 4 else 5

private theorem enough : 4 ≤ ticks p := by unfold ticks; split <;> omega

private theorem fault (hit : w.fetch l = some b) (kind : scalarRow b) (undef : b.eval w.vars s m = none) :
    ScalarTrace w 1 ⟨l,s,m⟩ .undefined :=
  .finish hit kind (by simp [step,hit,undef]) (by intros; simp)

variable (h : At a s d hi i z)
include h

private theorem At.reading (lt : i < hi) :
    ScalarTrace w 2 ⟨p.fallback,s,m⟩ (.running ⟨a.read,s,m⟩) := by
  have hd := h.header (m:=m)
  rw [if_pos lt] at hd
  exact hd.then_ (jump a.enter)

private theorem At.missed (lt : i < hi) (no : a.check = none) (bad : d.load? m i = none) :
    ScalarTrace w 3 ⟨p.fallback,s,m⟩ .undefined := by
  obtain ⟨⟨v,idx⟩,load⟩ := a.takes
  exact (h.reading lt).then_ (fault a.load rfl (by
    simp [Block.eval,C.Views.access,enabled,no,idx,integer h.index,load,v,h.input,bad]))

private theorem At.refused (lt : i < hi) (yes : a.check ≠ none) (outside : ¬ i < d.len) :
    ScalarTrace w 4 ⟨p.fallback,s,m⟩ (.returned false s m) := by
  obtain no | ⟨guard_,fail,ret⟩ := a.guarded
  · contradiction
  have disabled : enabled (lookup w.vars s) a.check = some false := by
    simp [enabled,guard_,Plan.within,test_lt h.index (sizeField h.input),outside]
  have miss : ScalarTrace w 1 ⟨a.read,s,m⟩ (.running ⟨a.fail,s,m⟩) :=
    ScalarTrace.one a.load rfl (by simp [Block.eval,C.Views.access,disabled,fail])
  exact ((h.reading lt).then_ miss).then_ (returned ret)

private theorem At.complete (stop : ¬ i < hi) (put : putWord w.vars s a.result z = some after_) :
    ScalarTrace w 3 ⟨p.fallback,s,m⟩ (.returned true after_ m) := by
  have hd := h.header (m:=m)
  rw [if_neg stop] at hd
  have leave_ : ScalarTrace w 1 ⟨a.stop,s,m⟩ (.running ⟨a.done,after_,m⟩) :=
    ScalarTrace.one a.leave_ rfl (by simp [Block.eval,integer h.seed,put])
  exact (hd.then_ leave_).then_ (returned a.ret)

private theorem At.overwrite (nz : i ≠ 0) (lt : i < hi) (read : d.load? m i = some b)
    (allowed : a.check = none ∨ i < d.len) :
    ScalarTrace w (ticks p) ⟨p.fallback,s,m⟩ (.running ⟨a.maskAt,combined a s z b,m⟩) := by
  have loaded := h.load lt b read allowed
  have calc_ := ScalarTrace.one a.reduce rfl (h.combine (l:=a.maskAt) (m:=m) b)
  unfold ticks
  split
  · rename_i yes
    have f := a.fork
    simp only [Branch.fork,if_pos yes] at f
    rw [f.1] at loaded
    exact loaded.then_ calc_
  · rename_i no
    have fork := h.fork b no (m:=m)
    rw [if_neg nz] at fork
    exact (loaded.then_ fork).then_ calc_

omit h
inductive Exit (n : Nat) : Status → Status → Prop where
  | same : Exit n st st
  | returned (eq : Program.PrefixEq n l r) : Exit n (.returned ok l data) (.returned ok r data)

include h

theorem residual (k : At a t d hi i z) (eq : ExceptAt (scratch a) s t) (valid : Lanes.Readable d m)
    (nz : i ≠ 0) (result_ : word? w.vars a.result = some idx) :
    ∃ n left right, ScalarTrace w n ⟨p.fallback,s,m⟩ left ∧
      C.Views.Prefix.tail w ⟨p.fallback,t,m⟩ (ticks p) = (n,right) ∧ Exit w.params.length left right := by
  have bound := enough (p:=p)
  by_cases below : i < hi
  · by_cases allow : a.check = none ∨ i < d.len
    · cases loaded : d.load? m i with
      | some b =>
        have pass := h.overwrite nz below loaded allow
        rw [eq.merged h b] at pass
        exact ⟨_,_,_,pass,(k.overwrite nz below loaded allow).tail (Nat.le_refl _) (fun _ _ => rfl),.same⟩
      | none =>
        have no : a.check = none := by
          obtain no | ok := allow
          · exact no
          · have := valid i ok; simp [loaded] at this
        exact ⟨_,_,_,h.missed below no loaded,(k.missed below no loaded).tail (by omega) (by simp),.same⟩
    · obtain ⟨yes,small⟩ := not_or.mp allow
      exact ⟨_,_,_,h.refused below yes small,(k.refused below yes small).tail bound (by simp),.returned eq.delivers⟩
  · have write (u : Slots) (fit : w.vars.length ≤ u.size) :=
      Paint.storeSlot (x:=z) result_ (Nat.lt_of_lt_of_le (word_bound result_) fit)
    exact ⟨_,_,_,h.complete below (write s h.size),(k.complete below (write t k.size)).tail (by omega) (by simp),
      .returned (eq.replace idx z).delivers⟩

end ViveProofs.Renderer.Views.Prefix
