-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Single.Kernel

namespace ViveProofs.Codes.Lookup.Single

open Vive.Core Reference

def slots (byLength : Bool) (a : Input) (s : Locals) : Slots :=
  let rest := if byLength then [] else [s 27, s 28, s 29, s 30, s 31, s 32, s 33, s 34, s 35]
  ([Library.Bytes.view a.view, none, s 2, s 3, s 4, s 5, s 6, s 7, s 8, s 9, s 10,
    s 11, s 12, s 13, s 14, s 15, s 16, s 17, s 18, s 19, s 20, s 21, s 22,
    s 23, s 24, s 25, s 26] ++ rest).toArray

def Ends (_k : Kernel p q byLength) (a : Input) (pc : Nat) (s : Locals) (tag : Option UInt64) :=
  ∃ fuel, Library.Returns p a.policy fuel ⟨q,pc,slots byLength a s⟩ a.mem tag.isSome (answer a.view tag) a.mem

variable (k : Kernel p q byLength) {a : Input} {s : Locals}

theorem Kernel.write (site : q.code[pc]? = some (.step op next no)) (i : Nat) (v : UInt64)
    (step_ : runOp a.policy (slots byLength a s) a.mem op = .ok ⟨true,slots byLength a (s.put i v),a.mem⟩)
    (rest : Ends k a next (s.put i v) value) : Ends k a pc s value := by
  obtain ⟨n,h⟩ := rest
  exact ⟨n+1,h.before (Library.step site step_)⟩

theorem Kernel.test (site : q.code[pc]? = some (.step op yes no)) (ok : Bool)
    (step_ : runOp a.policy (slots byLength a s) a.mem op = .ok ⟨ok,slots byLength a s,a.mem⟩)
    (rest : Ends k a (if ok then yes else no) s value) : Ends k a pc s value := by
  obtain ⟨n,h⟩ := rest
  exact ⟨n+1,h.before (Library.step site step_)⟩

theorem Kernel.jump (site : q.code[pc]? = some (.jump next))
    (rest : Ends k a next s value) : Ends k a pc s value := by
  obtain ⟨n,h⟩ := rest
  exact ⟨n+1,h.before (Library.jump site)⟩

theorem Kernel.refuse : Ends k a (refused byLength) s none := by
  cases byLength <;> exact ⟨1,slots k.mode a s,Library.ret (k.form.site (refused k.mode)),rfl⟩

private def field (v : UInt64) : Slots := #[Library.word v]

theorem Kernel.fetch (w : Table p) (site : q.code[pc]? = some (.step (.call w.name [] [i] []) next (refused byLength)))
    (v : UInt64) (input : (slots byLength a s)[i]! = Library.word v)
    (held : ∀ t, restoreArgs (moveArgs (slots byLength a s) [i]) [i] #[Library.word t] = slots byLength a (s.put i t))
    (rest : let cell := w.words[v.toNat]?
            Ends k a (if cell.isSome then next else (refused byLength)) (s.put i (cell.getD v)) value) :
    Ends k a pc s value := by
  obtain ⟨n,h⟩ := rest
  have passed : ([i].map fun j => (slots byLength a s)[j]!).toArray = field v := by
    simp [input,field]
  exact ⟨2+1+n,Library.Worker.call w site passed (w.run v) (by change 1 ≤ 1; decide) (held _) h⟩

theorem Kernel.window (site : q.code[pc]? = some (.step (.byteLoad dst 0 arg l) next (refused byLength)))
    (pos : UInt64) (input : readArg (slots byLength a s) arg = .ok pos)
    (write : ∀ w, (slots byLength a s).set! dst (Library.word w) = slots byLength a (s.put dst w))
    (hit : ∀ w, read a.data pos l = some w → Ends k a next (s.put dst w) result)
    (miss : read a.data pos l = none → result = none) :
    Ends k a pc s result := by
  have seen : readByteView (slots byLength a s) 0 = .ok a.view := by cases byLength <;> rfl
  by_cases fit : pos.toNat+l.bytes ≤ a.view.length
  · have room := Nat.not_lt_of_le fit
    have get : read a.data pos l = some (octets a.data pos.toNat l) := by simp [read,Input.data,fit]
    refine k.write site dst _ ?_ (hit _ get)
    simp only [runOp,seen,input,room,↓reduceIte,bind,pure,Except.bind,Except.pure,octets_eq a fit]
    exact congrArg (fun t => Except.ok (Reference.Effect.mk true t a.mem)) (write _)
  · have room := Nat.lt_of_not_ge fit
    have stop : read a.data pos l = none := by simp [read,Input.data,fit]
    rw [miss stop]
    refine k.test site false ?_ k.refuse
    simp [runOp,seen,input,room,bind,pure,Except.bind,Except.pure]

theorem Kernel.access (w : Table p) (site : q.code[pc]? = some (.step (.call w.name [] [i] []) next (refused byLength)))
    (v : UInt64) (input : (slots byLength a s)[i]! = Library.word v)
    (held : ∀ t, restoreArgs (moveArgs (slots byLength a s) [i]) [i] #[Library.word t] = slots byLength a (s.put i t))
    (hit : ∀ x, w.words[v.toNat]? = some x → Ends k a next (s.put i x) value)
    (miss : w.words[v.toNat]? = none → value = none) :
    Ends k a pc s value := by
  refine k.fetch w site v input held ?_
  cases found : w.words[v.toNat]? with
  | none => rw [miss found]; exact k.refuse
  | some x => exact hit x found

end ViveProofs.Codes.Lookup.Single
