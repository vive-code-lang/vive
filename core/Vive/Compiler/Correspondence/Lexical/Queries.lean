-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.AccessSteps
import Vive.Compiler.Correspondence.Lexical.Pins
import Vive.Compiler.Correspondence.Lexical.Writeback

/-! Identify a source request at one selected instruction. The
    verifier checks the original view descriptor, each ordered operand
    and every possible result, including its resulting memory. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR Core.Reference

structure Query (q : CheckedProc) (pc : Nat) (s : State) (root : String) (kind : Access) (ts : Terms) where
  instr : Op
  yes : Nat
  no : Nat
  dst : Option Nat
  modes : List (Option Row)
  location : q.code[pc]? = some (.step instr yes no)
  room : ∀ i ∈ dst, i < q.decl.slots.length
  step : ∀ {v slots}, s.Valid v slots q.decl.slots.length → ∃ d, v.roots root = some d ∧
    ∀ policy mem, let out := kind.apply d mem (ts.eval v)
      runOp policy slots mem instr = .ok (Access.effect out dst slots) ∧ ∃ r ∈ modes, fitsReply r out.1

private theorem live (value : slots[i]? = some (some v)) : liveAt slots i = .ok v := by simp [liveAt,value]

def State.readOperand (s : State) (arg : Arg) (t : Term) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width → readArg slots arg = .ok (t.eval v))) := do
  let ⟨found,read⟩ ← s.bank.operand arg
  let same ← s.same found t
  return ⟨fun {v} _ _ h => by rw [←same.down v h.facts]; exact Bank.read h.bank read⟩

def State.readWords (s : State) (root : String) (src : Nat) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width →
      ∃ xs, v.roots root = some (.words xs) ∧ liveAt slots src = .ok (.span xs))) := do
  let held ← s.checkPort ⟨root,.words,src⟩
  return ⟨fun valid => by
    obtain ⟨v,eq,k,loc⟩ := held.down valid
    cases v with
    | words xs => exact ⟨xs,eq,live loc⟩
    | bytes _ => cases k⟩

def State.readBytes (s : State) (root : String) (src : Nat) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width →
      ∃ b, v.roots root = some (.bytes b) ∧ liveAt slots src = .ok (.byteView b))) := do
  let held ← s.checkPort ⟨root,.bytes,src⟩
  return ⟨fun valid => by
    obtain ⟨v,eq,k,loc⟩ := held.down valid
    cases v with
    | words _ => cases k
    | bytes b => exact ⟨b,eq,live loc⟩⟩

namespace Query
variable {dst : Nat}

private def roomFor (q : CheckedProc) (dst : Nat) : Result (PLift (∀ i ∈ some dst, i < q.decl.slots.length)) :=
  if h : dst < q.decl.slots.length then .ok ⟨by simpa using h⟩ else .error "expected an in-frame destination"

private def length (root : String) (s : State)
    {q : CheckedProc} (loc : q.code[pc]? = some (.step (.len dst src) y n)) :
    Result (Query q pc s root .length []) := do
  let room ← roomFor q dst
  let ⟨_,held⟩ ← s.port root src
  return ⟨_,y,n,some dst,[some [.word]],loc,room.down,fun valid => by
    obtain ⟨d,eq,_,a⟩ := held valid
    exact ⟨d,eq,fun _ _ => ⟨Access.length_step (live a),some [.word],by simp,Domain.contains_word _,True.intro⟩⟩⟩

private theorem fits {d : Domain} (ok : ∀ w ∈ value, d.contains w) :
    ∃ r ∈ [none,some [d]], fitsReply r (Packet.atom value) := by
  cases value with
  | none => exact ⟨none,by simp,True.intro⟩
  | some x => exact ⟨some [d],by simp,ok x rfl,True.intro⟩

private def words (root : String) (s : State) (idx : Term)
    {q : CheckedProc} (loc : q.code[pc]? = some (.step (.load dst src off) y n)) :
    Result (Query q pc s root .element [idx]) := do
  let room ← roomFor q dst
  let held ← s.readWords root src
  let index ← s.readOperand off idx
  return ⟨_,y,n,some dst,[none,some [.word]],loc,room.down,fun valid => by
    obtain ⟨xs,eq,v⟩ := held.down valid
    exact ⟨_,eq,fun _ _ => ⟨Access.word_step v (index.down valid),fits (fun x _ => Domain.contains_word x)⟩⟩⟩

private def octets (l : ByteLayout) : Domain := ⟨0,l.maxValue,false⟩

private def bytes (root : String) (s : State) (idx : Term)
    {q : CheckedProc} (loc : q.code[pc]? = some (.step (.byteLoad dst src off l) y n)) :
    Result (Query q pc s root (.fromLayout l) [idx]) := do
  let room ← roomFor q dst
  let held ← s.readBytes root src
  let index ← s.readOperand off idx
  return ⟨_,y,n,some dst,[none,some [octets l]],loc,room.down,fun valid => by
    obtain ⟨b,eq,v⟩ := held.down valid
    refine ⟨_,eq,fun _ _ => ⟨Access.byte_step v (index.down valid),?_⟩⟩
    simp only [Terms.eval,List.map_cons,List.map_nil,Access.selected]
    apply fits
    intro w val
    rw [Domain.between]; exact ⟨UInt64.zero_le,Access.readPacked_bound val⟩⟩

private def store (root : String) (s : State) (idx x : Term)
    {q : CheckedProc} (loc : q.code[pc]? = some (.step (.byteStore src off val .u8) y n)) :
    Result (Query q pc s root .store [idx,x]) := do
  let held ← s.readBytes root src
  let index ← s.readOperand off idx
  let word ← s.readOperand val x
  return ⟨_,y,n,none,[none,some []],loc,by simp,fun valid => by
    obtain ⟨b,eq,v⟩ := held.down valid
    refine ⟨_,eq,fun _ _ => ⟨Access.store_step v (index.down valid) (word.down valid),?_⟩⟩
    simp only [Terms.eval,List.map_cons,List.map_nil,Access.apply,writeByte]
    split
    · exact ⟨some [],by simp,True.intro⟩
    · exact ⟨none,by simp,True.intro⟩⟩

def read (q : CheckedProc) (pc : Nat) (s : State) (root : String) (op : Access) (ts : Terms) :
    Result (Query q pc s root op ts) :=
  match loc : q.code[pc]?, op, ts with
  | some (.step (.len ..) ..), .length, [] => length root s loc
  | some (.step (.load ..) ..), .element, [i] => words root s i loc
  | some (.step (.byteLoad _ _ _ l) ..), k, [i] =>
    if h : Access.fromLayout l = k then h ▸ bytes root s i loc else .error "different byte layout"
  | some (.step (.byteStore _ _ _ .u8) ..), .store, [i,x] => store root s i x loc
  | _, _,_ => .error s!"expected operation on '{root}' at PC {pc}"

end Query

end Vive.Compiler.Correspondence.Lexical
