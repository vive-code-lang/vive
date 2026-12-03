-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Local
import Vive.Compiler.Optimization.InlineAccess
import Vive.Compiler.Optimization.Segment

/-! Access helpers can stage an operand or the read result in private
locals. The same single-access summary remains valid across a chain
of copies, including when the read takes its refusal edge. -/

namespace Vive.Compiler.Optimization.InlineAccess
open Core Reference Reference.Machine Visibility
variable {s : Slots}

def Summary (p : Checked) (proc : CheckedProc) (access : ExactAccess) (start : Nat) :=
  ∀ {policy slots m out} (stack : List Continuation), slots.size = proc.decl.slots.length →
    runOp policy slots m (operation access) = .ok out →
    ∃ pc returned, proc.code[pc]? = some (.ret out.ok) ∧ PrefixEqual proc.decl.args.length returned out.slots ∧
      Segment p policy ⟨proc,start,slots⟩ stack m ⟨proc,pc,returned⟩ stack out.mem

structure Helper (p : Checked) (proc : CheckedProc) (pc := 0) where
  access : ExactAccess
  run : Summary p proc access pc

private theorem regular (access : ExactAccess) : ordinary (.step (operation access) y n) := by
  obtain ⟨_,_,fmt,payload⟩ := access
  cases payload <;> cases fmt <;> rfl

theorem advanceRegular (site : f.proc.code[f.pc]? = some (.step op y n)) (ord : ordinary (.step op y n))
    (raw : runOp policy f.slots m op = .ok out) :
    advance p policy f stack m = .ok (.next ⟨f.proc,if out.ok then y else n,out.slots⟩ stack out.mem) := by
  rw [performed site ord]
  simp only [perform,raw,Except.map]

theorem direct (initial : proc.code[pc]? = some (.step (operation a) y n))
    (yes : proc.code[y]? = some (.ret true)) (no : proc.code[n]? = some (.ret false)) : Summary p proc a pc := by
  intro policy actual m out stack _ done
  refine ⟨if out.ok then y else n,out.slots,?_,fun _ _ => rfl,?_⟩
  · cases out.ok <;> assumption
  · exact .cons (advanceRegular (f := ⟨proc,pc,actual⟩) initial (regular a) done) .nil


private theorem prefixSet (tmp : n ≤ i) (s : Slots) (x y : Option Value) (d : Nat) :
    PrefixEqual n ((s.set! i x).set! d y) (s.set! d y) := by
  intro j h
  have other : i ≠ j := by omega
  simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,other]

private theorem assigned (site : proc.code[pc]? = some (.step (.set d a) y n)) (at_ : readArg s a = .ok v) :
    advance p policy ⟨proc,pc,s⟩ stack m = .ok (.next ⟨proc,y,s.set! d (some (.word v))⟩ stack m) := by
  rw [performed (f := ⟨proc,pc,s⟩) site rfl]
  simp only [perform,Except.map,runOp,at_,bind,Except.bind,pure,Except.pure,↓reduceIte]

private theorem jump (site : proc.code[pc]? = some (.jump y)) :
    advance p policy ⟨proc,pc,s⟩ stack m = .ok (.next ⟨proc,y,s⟩ stack m) := by simp [advance,site,pure,Except.pure]

private theorem readWritten (bound : i < s.size) : readArg (s.set! i (some (.word v))) (.reg i) = .ok v := by
  simp only [readArg,liveAt_set_self bound,bind,Except.bind,pure,Except.pure]

def scratch (proc : CheckedProc) (i : Nat) := proc.decl.args.length ≤ i ∧ i < proc.decl.slots.length
instance (proc i) : Decidable (scratch proc i) := inferInstanceAs (Decidable (_ ∧ _))

/-- On success, the loaded word travels through zero or more private
positions before reaching its result position. -/
inductive Publication (q : CheckedProc) : Nat → Nat → Nat → Prop where
  | done (h : q.code[pc]? = some (.ret true)) : Publication q pc d d
  | jump (h : q.code[pc]? = some (.jump y)) (cont : Publication q y i d) : Publication q pc i d
  | copy (h : q.code[pc]? = some (.step (.set j (.reg i)) y n)) (tmp : scratch q i)
      (cont : Publication q y j d) : Publication q pc i d

def publishes? (q : CheckedProc) : Nat → (pc input : Nat) → Option {dst // Publication q pc input dst}
  | 0,_,_ => none
  | steps+1,pc,input =>
    match h : (q.code[pc]? : Option Instr) with
    | some (.ret true) => some ⟨input,.done h⟩
    | some (.jump y) => (publishes? q steps y input).map fun k => ⟨k.val,.jump h k.property⟩
    | some (.step (.set j (.reg i)) y _) =>
      if ok : input = i ∧ scratch q i then
        (publishes? q steps y j).map fun k => ⟨k.val,by rw [ok.1]; exact .copy h ok.2 k.property⟩
      else none
    | _ => none

private theorem Publication.run (publication : Publication q pc i d) (len : s.size = q.decl.slots.length) :
    ∃ stop slots, q.code[stop]? = some (.ret true) ∧ PrefixEqual q.decl.args.length slots (s.set! d (some (.word v))) ∧
      Segment p policy ⟨q,pc,s.set! i (some (.word v))⟩ stack m ⟨q,stop,slots⟩ stack m := by
  induction publication generalizing s with
  | done site => exact ⟨_,_,site,fun _ _ => rfl,.nil⟩
  | jump site _ ih =>
    obtain ⟨_,_,exit,eq,steps⟩ := ih len
    exact ⟨_,_,exit,eq,.cons (InlineAccess.jump site) steps⟩
  | @copy _ i j y _ d site valid _ ih =>
    have wrote : readArg (s.set! i (some (.word v))) (.reg i) = .ok v := readWritten (by rw [len]; exact valid.2)
    obtain ⟨_,_,exit,eq,steps⟩ := ih (s := s.set! i (some (.word v))) (by simp [Array.set!_eq_setIfInBounds,len])
    exact ⟨_,_,exit,fun j h => (eq j h).trans (prefixSet valid.1 _ _ _ _ j h),.cons (assigned site wrote) steps⟩

theorem stagedResult (site : q.code[pc]? = some (.step (load fmt view index tmp) y n))
    (yes : Publication q y tmp dst) (no : q.code[n]? = some (.ret false)) :
    Summary p q ⟨view,index,fmt,.read dst⟩ pc := by
  intro policy s m out stack len raw
  obtain ⟨v,ix,result,at_,index_,rfl,replay⟩ := sample (fmt := fmt) raw
  have start := advanceRegular (p := p) (f := ⟨q,pc,s⟩) (stack := stack) site
    (regular ⟨view,index,fmt,.read tmp⟩) (replay (dst := tmp) at_ index_)
  cases result with
  | none => exact ⟨n,s,no,fun _ _ => rfl,.cons start .nil⟩
  | some w =>
    obtain ⟨_,_,exit,eq,steps⟩ := yes.run (p := p) (policy := policy) (v := w) (m := m) (stack := stack) len
    exact ⟨_,_,exit,eq,.cons start steps⟩

private def before (tmp : Nat) (arg index : Arg) : Arg := if index = .reg tmp then arg else index

private def ready (tmp : Nat) (arg index : Arg) := (arg matches .lit _) || arg == before tmp arg index

private theorem input (ok : ready tmp arg index) (at_ : readArg s (before tmp arg index) = .ok v) :
    ∃ w, readArg s arg = .ok w := by
  rcases Bool.or_eq_true_iff.mp ok with literal|same
  · cases arg <;> first | exact ⟨_,rfl⟩ | contradiction
  · rw [←eq_of_beq same] at at_; exact ⟨v,at_⟩

private theorem indexAfter (inside : tmp < s.size) (at_ : readArg s (before tmp arg index) = .ok v)
    (read : readArg s arg = .ok w) : readArg (s.set! tmp (some (.word w))) index = .ok v := by
  unfold before at at_
  split at at_
  · rename_i same
    subst index
    have equal := Except.ok.inj (read.symm.trans at_)
    subst w
    exact readWritten inside
  · rename_i other
    cases index with
    | reg j =>
      have apart : tmp ≠ j := fun eq => other (by rw [eq])
      simpa only [readArg,liveAt_set_other apart] using at_
    | lit _ => exact at_

private theorem prefixResult (private_ : n ≤ i) (value : Option UInt64) :
    PrefixEqual n (result (s.set! i v) m d value).slots (result s m d value).slots := by
  cases value
  · intro k inside; exact Ownership.set_other _ _ (by omega)
  · exact prefixSet private_ _ _ _ _

private theorem stagedIndex (site : q.code[pc]? = some (.step (.set tmp x) y z)) (valid : scratch q tmp)
    (operand : ready tmp x index) (different : tmp ≠ view) (rest : Summary p q ⟨view,index,fmt,.read dst⟩ y) :
    Summary p q ⟨view,before tmp x index,fmt,.read dst⟩ pc := by
  intro policy s m out stack len raw
  obtain ⟨v,ix,value,at_,read,rfl,replay⟩ := sample (fmt := fmt) raw
  obtain ⟨w,word⟩ := input operand read
  let t := s.set! tmp (some (.word w))
  have ix' : readArg t index = .ok ix := indexAfter (by rw [len]; exact valid.2) read word
  have got : liveAt t view = .ok v := (liveAt_set_other different).trans at_
  have next := replay (dst := dst) got ix'
  obtain ⟨stop,slots,ret,eq,trace⟩ := rest stack (by simp [t,Array.set!_eq_setIfInBounds,len]) next
  cases value <;> exact ⟨stop,slots,ret,fun j h => (eq j h).trans (prefixResult valid.1 _ j h),.cons (assigned site word) trace⟩

def throughCopy (next : Helper p q y) (site : q.code[pc]? = some (.step (.set tmp arg) y n)) : Option (Helper p q pc) :=
  match next with
  | ⟨⟨view,idx,_,.read _⟩,run⟩ =>
    if h : scratch q tmp ∧ ready tmp arg idx ∧ tmp ≠ view then
      some ⟨_,stagedIndex site h.1 h.2.1 h.2.2 run⟩
    else none
  | _ => none

def throughJump (next : Helper p q y) (site : q.code[pc]? = some (.jump y)) : Helper p q pc :=
  ⟨next.access, by
    intro policy s mem out stack len raw
    obtain ⟨_,_,exit,eq,path⟩ := next.run stack len raw
    exact ⟨_,_,exit,eq,.cons (jump site) path⟩⟩

def atAccess? (a : ExactAccess) (site : q.code[pc]? = some (.step (operation a) y n)) : Option (Helper p q pc) := do
  if no : q.code[n]? = some (.ret false) then
    if yes : q.code[y]? = some (.ret true) then return ⟨a,direct site yes no⟩
    match a with
    | ⟨view,index,fmt,.read tmp⟩ =>
      let dst ← publishes? q q.code.size y tmp
      return ⟨⟨view,index,fmt,.read dst⟩,stagedResult site dst.property no⟩
    | _ => none
  none

end Vive.Compiler.Optimization.InlineAccess
