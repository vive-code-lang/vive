-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Kernel
import ViveProofs.Codes.Lookup.Memory

namespace ViveProofs.Codes.Lookup

open Vive.Core Reference

/-- Reference inputs to the spelling worker. -/
structure Input where
  policy : RunPolicy
  mem : Memory
  view : ByteView
  sized : view.length < UInt64.size

abbrev Input.len (a : Input) := a.view.length
abbrev Input.n (a : Input) := a.len.toUInt64
abbrev Input.data (a : Input) := contents a.mem a.view

theorem Input.size (a : Input) : a.n.toNat = a.len := UInt64.toNat_ofNat_of_lt' a.sized

def answer (v : ByteView) (tag : Option UInt64) : Slots :=
  #[Library.Bytes.view v, tag.map Value.word]

abbrev Locals := Nat → Option Value

def Locals.put (s : Locals) (i : Nat) (v : UInt64) : Locals :=
  fun j => if j = i then Library.word v else s j

def slots (a : Input) (s : Locals) : Slots :=
  #[Library.Bytes.view a.view, none, s 2, s 3, s 4, s 5, s 6, s 7, s 8, s 9, s 10,
    s 11, s 12, s 13, s 14, s 15, s 16, s 17, s 18, s 19, s 20, s 21, s 22,
    s 23, s 24, s 25, s 26, s 27, s 28, s 29, s 30, s 31, s 32, s 33, s 34,
    s 35, s 36, s 37, s 38, s 39, s 40, s 41, s 42]

def Ends (_k : Kernel p q) (a : Input) (pc : Nat) (s : Locals) (tag : Option UInt64) :=
  ∃ fuel, Library.Returns p a.policy fuel ⟨q,pc,slots a s⟩ a.mem tag.isSome (answer a.view tag) a.mem

variable (k : Kernel p q) {a : Input} {s : Locals}

theorem Kernel.write (site : q.code[pc]? = some (.step op next no)) (i : Nat) (v : UInt64)
    (step_ : runOp a.policy (slots a s) a.mem op = .ok ⟨true,slots a (s.put i v),a.mem⟩)
    (rest : Ends k a next (s.put i v) value) : Ends k a pc s value := by
  obtain ⟨n,h⟩ := rest
  exact ⟨n+1,h.before (Library.step site step_)⟩

theorem Kernel.test (site : q.code[pc]? = some (.step op yes no)) (ok : Bool)
    (step_ : runOp a.policy (slots a s) a.mem op = .ok ⟨ok,slots a s,a.mem⟩)
    (rest : Ends k a (if ok then yes else no) s value) : Ends k a pc s value := by
  obtain ⟨n,h⟩ := rest
  exact ⟨n+1,h.before (Library.step site step_)⟩

theorem Kernel.jump (site : q.code[pc]? = some (.jump next))
    (rest : Ends k a next s value) : Ends k a pc s value := by
  obtain ⟨n,h⟩ := rest
  exact ⟨n+1,h.before (Library.jump site)⟩

theorem Kernel.refuse : Ends k a 82 s none :=
  ⟨1,slots a s,Library.ret (k.form.site 82),rfl⟩

private def field (v : UInt64) : Slots := #[Library.word v]

private theorem Table.run (w : Table p) (v : UInt64) :
    let cell := w.words[v.toNat]?
    Library.Returns p policy 2 (Machine.frame w.proc (field v)) mem cell.isSome (field (cell.getD v)) mem := by
  have empty := entry_vacant_locals w.cert.vacant (field v)
  have read : readArg (field v) (.reg 0) = .ok v := rfl
  unfold Table.words
  cases valid : w.cert.table.words[v.toNat]? with
  | none =>
    refine ⟨field v,?_,rfl⟩
    simp [Machine.exec,Machine.advance,Machine.frame,empty,w.cert.load,runOp,read,valid,w.cert.miss,
      bind,pure,Except.bind,Except.pure]
  | some t =>
    refine ⟨field t,?_,rfl⟩
    simp [Machine.exec,Machine.advance,Machine.frame,empty,w.cert.load,runOp,read,valid,w.cert.hit,
      bind,pure,Except.bind,Except.pure]
    rfl

theorem Kernel.fetch (w : Table p) (site : q.code[pc]? = some (.step (.call w.name [] [i] []) next 82))
    (v : UInt64) (input : (slots a s)[i]! = Library.word v)
    (held : ∀ t, restoreArgs (moveArgs (slots a s) [i]) [i] #[Library.word t] = slots a (s.put i t))
    (rest : let cell := w.words[v.toNat]?
            Ends k a (if cell.isSome then next else 82) (s.put i (cell.getD v)) value) :
    Ends k a pc s value := by
  obtain ⟨n,h⟩ := rest
  have passed : ([i].map fun j => (slots a s)[j]!).toArray = field v := by
    simp [input,field]
  exact ⟨2+1+n,Library.Worker.call w site passed (w.run v) (by simp [field]) (held _) h⟩

theorem Kernel.tag (v : UInt64) : Ends k a 76 (s.put 42 v) (some v) := by
  let out := (slots a (s.put 42 v)).set! 1 (Library.word v)
  have wrote : runOp a.policy (slots a (s.put 42 v)) a.mem (.set 1 (.reg 42)) = .ok ⟨true,out,a.mem⟩ := rfl
  exact ⟨2,out,(Library.step (k.form.site 76) wrote).trans (Library.ret (k.form.site 77)),rfl⟩

end ViveProofs.Codes.Lookup
