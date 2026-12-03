-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Score.Select

/-! Evaluate the receiver and total offered at the public
    call boundary. A successful response adds the final
    row counter to the host total. Refusal retains the
    incoming bytes and limit with an empty result slot. -/
namespace Vive.Core.Reference.Library.VisitLines.Score

def operands (part : ByteView) (limit : UInt64) : Slots := #[some (.byteView part),word limit,none]
def resultSlots (part : ByteView) (limit : UInt64) (val : Option UInt64) : Slots :=
  #[some (.byteView part),word limit,val.map Value.word]

def result (c : Config) (lim : UInt64) (xs : List ByteView) :=
  amount lim xs (weighted c c.first (accepted lim xs) + row c c.first (accepted lim xs).length)

def observed (c : Config) (policy : RunPolicy) (data : ByteView) (lim : UInt64) (m : Memory) : Sample none :=
  let lines := accepted lim (views m data)
  ⟨⟨data,lim,row c c.first lines.length,weighted c c.first lines,policy,m⟩,fun _ impossible => by cases impossible⟩

private theorem header (c : Config) (s : Sample none) :
    (env c none s).slots (params c) = args (c.capture s.val.limit c.first) s.val.data := by
  unfold params capture Config.capture
  split <;> rfl

private theorem resume_ (c : Config) (s : Sample none) (tag : Bool) :
    (env c none s).slots (received c tag) =
      published (c.capture s.val.limit s.val.rows) s.val.data (if tag then some s.val.total else none) := by
  unfold received capture Config.capture
  cases tag <;> split <;> rfl

def hostOut (c : Config) (data : ByteView) (lim : UInt64) (m : Memory) : Effect :=
  let xs := views m data
  let pre := accepted lim xs
  let value := amount lim xs (weighted c c.first pre)
  ⟨value.isSome,published (c.capture lim (row c c.first pre.length)) data value,m⟩

theorem initial_eq (c : Config) (lim : UInt64) (m : Memory) (v : ByteView) :
    initial c lim m v = ⟨(initial c lim m v).turns,
      .returned (c.capture lim (row c c.first (accepted lim (views m v)).length))
      (amount lim (views m v) (weighted c c.first (accepted lim (views m v)))),m⟩ := by
  simp only [initial,survey,UInt64.zero_add]

def Supplied (c : Config) (data : ByteView) (lim : UInt64) (m : Memory) (oracle : Provider.Oracle σ) (h k : σ) :=
  Transfer.Replied oracle symbol (args (c.capture lim c.first) data) m h (hostOut c data lim m) k

theorem Plan.supplied (b : Plan src p q) (enough : b.callback.bound ≤ fuel) :
    Supplied b.config v lim m (b.binding.driver policy fuel).oracle log (log ++ (initial b.config lim m v).turns) := by
  have ran := b.callback.scanned (policy := policy) (lim := lim) (m := m) (data := v) enough
  rw [initial_eq] at ran
  exact b.binding.replies ran

private theorem finalSlots (s : Sample none) (tag : Bool) :
    (env c none s).slots (final_ tag) = resultSlots s.val.data s.val.limit (if tag then some (s.val.total+s.val.rows) else none) := by
  cases tag <;> rfl

private theorem amount_tag (lim : UInt64) (xs : List ByteView) (weight_ : UInt64) :
    (amount lim xs weight_).isSome = (rest lim xs).isEmpty := by
  unfold amount; split <;> simp_all

theorem Plan.response (b : Plan src p q) {oracle : Provider.Oracle σ}
    (call_ : Supplied b.config data lim m oracle h k) :
    let result_ := result b.config lim (views m data)
    Transfer.Unique p policy oracle q (operands data lim) m h result_.isSome (resultSlots data lim result_) k := by
  let c := b.config
  let x := observed c policy data lim m
  let tag := (rest lim (views m data)).isEmpty
  have row_ : (result c lim (views m data)).isSome = tag := amount_tag ..
  have hs : Transfer.Replied oracle symbol ((env c none x).slots (params c)) ((env c none x).memory 0) h
      ⟨tag,(env c none x).slots (received c tag),(env c none x).memory 0⟩ k := by
    rw [header,resume_]
    unfold Supplied at call_
    simp only [hostOut,amount_tag] at call_
    exact call_
  have ran := b.root.unique (x := x) hs
  rw [finalSlots] at ran
  dsimp only
  rw [row_]
  exact ran

end Vive.Core.Reference.Library.VisitLines.Score
