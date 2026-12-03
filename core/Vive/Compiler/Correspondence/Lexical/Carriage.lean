-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.PartOrder
import Vive.Compiler.Correspondence.Lexical.Cut

/-! Moving a word or descriptor transfers its symbolic contents.
    Dropping one of these non-owning values clears its place without
    changing the memory that it describes. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Move
variable {q : CheckedProc} {s : State}

private def movable : Cell → Bool
  | .vacant | .unknown => false
  | _ => true

private def carriage (s : State) (i : Nat) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width →
      ∃ x, liveAt slots i = .ok x ∧ (s.bank i).holds v (some (some x)) ∧ ∀ m, release x m = m)) := do
  if h : movable (s.bank i) then
    return ⟨fun valid => by
      have loc := valid.bank i
      cases eq : s.bank i <;> rw [eq] at h loc
      · cases h
      · cases h
      · exact ⟨_,held_live loc,rfl,fun m => by simp [release]⟩
      · obtain ⟨v,known,kind,seen⟩ := loc
        exact ⟨_,held_live seen,⟨v,known,kind,rfl⟩,fun m => by cases v <;> simp [Borrow.encode,release]⟩
      all_goals
        obtain ⟨p,v,known,sel,seen⟩ := loc
        exact ⟨_,held_live seen,⟨p,v,known,sel,rfl⟩,fun m => by simp [release]⟩⟩
  throw "expected a live, non-owning place"

private def room (q : CheckedProc) (i : Nat) : Result (PLift (i < q.decl.slots.length)) :=
  if h : i < q.decl.slots.length then .ok ⟨h⟩ else .error "place outside the frame"

def transfer (at_ : q.code[pc]? = some (.step (.move src dst) yes no)) : Result (Move q pc s) := do
  let read ← carriage s src
  let roomSrc ← room q src
  let roomDst ← room q dst
  let t := {s with bank := (s.bank.put src .vacant).put dst (s.bank src)}
  return .one (.here yes t) (fun {v} {slots} hv => by
    obtain ⟨x,seen,h,_⟩ := read.down hv
    have base := Bank.updated (cell := .vacant) (val := none) hv.bank (hv.size.symm ▸ roomSrc.down) rfl
    have ok := Bank.updated base (dst := dst) (by simpa [hv.size] using roomDst.down) h
    exact ⟨_,⟨hv.facts,ok,by simpa using hv.size,hv.measured⟩,fun _ _ _ => by
      simp [Node.here,Site.target,Machine.advance,at_,runOp,seen,bind,Except.bind,pure,Except.pure]⟩)

def drop (at_ : q.code[pc]? = some (.step (.drop src) yes no)) : Result (Move q pc s) := do
  let read ← carriage s src
  let inside ← room q src
  let t := {s with bank := s.bank.put src .vacant}
  return .one (.here yes t) (fun {v} {slots} hv => by
    obtain ⟨x,seen,_,rel⟩ := read.down hv
    have base := Bank.updated (cell := .vacant) (val := none) hv.bank (hv.size.symm ▸ inside.down) rfl
    exact ⟨_,⟨hv.facts,base,by simpa using hv.size,hv.measured⟩,fun _ _ _ => by
      simp [Node.here,Site.target,Machine.advance,at_,runOp,seen,rel,bind,Except.bind,pure,Except.pure]⟩)

def openBytes (at_ : q.code[pc]? = some (.step (.openWindow ⟨dst,src,a,b,none⟩) yes no)) :
    Result (Move q pc s) := do
  let inside ← room q dst
  let ⟨cell,select⟩ ← Subregion.narrow s src ⟨0,a,b⟩
  let t := {s with bank := s.bank.put dst cell}
  return .one (.here yes t) (fun {v} {slots} hv => by
    obtain ⟨p,child,seen,⟨lo,size,start,sz,open_⟩,atSlot⟩ := select hv
    change readArg slots a = _ at start
    change readArg slots b = _ at sz
    have base := Bank.updated hv.bank (hv.size.symm ▸ inside.down) atSlot
    exact ⟨_,⟨hv.facts,base,by simpa using hv.size,hv.measured⟩,fun _ _ _ => by
      simp [Node.here,Site.target,Machine.advance,at_,runOp,seen,readWindowStart,start,sz,open_,
        bind,Except.bind,pure,Except.pure]⟩)

def through (q : CheckedProc) (pc : Nat) (s : State) (bounds : Terms) : Result (Move q pc s) :=
  match h : q.code[pc]? with
  | some (.step (.cmp .le ..) ..) => if s.sizes.isEmpty then compare h else Subregion.compare h
  | some (.step (.openWindow ⟨_,_,_,_,none⟩) ..) => openBytes h
  | some (.step (.openSpan ..) ..) => openSpan bounds h
  | some (.step (.move ..) ..) => transfer h
  | some (.step (.drop ..) ..) => drop h
  | _ => read q pc s

end Move

end Vive.Compiler.Correspondence.Lexical
