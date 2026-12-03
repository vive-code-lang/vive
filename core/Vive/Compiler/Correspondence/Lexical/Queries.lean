-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.AccessSteps
import Vive.Compiler.Correspondence.Lexical.AccessPath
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

namespace Query

private abbrev Via (p : AccessPath) (q : CheckedProc) (pc : Nat) (s : State) (root : String) (op : Access) (ts : Terms) :=
  Query q pc s root (p.kind op) (p.arguments ts)

variable {dst : Nat}

private def roomFor (q : CheckedProc) (dst : Nat) : Result (PLift (∀ i ∈ some dst, i < q.decl.slots.length)) :=
  if h : dst < q.decl.slots.length then .ok ⟨by simpa using h⟩ else .error "expected an in-frame destination"

private def length (path : AccessPath) (root : String) (s : State)
    {q : CheckedProc} (loc : q.code[pc]? = some (.step (.len dst src) y n)) :
    Result (Via path q pc s root .length []) := do
  let room ← roomFor q dst
  let ⟨_,held⟩ ← path.locate s root src
  return ⟨_,y,n,some dst,[some [.word]],loc,room.down,fun valid => by
    obtain ⟨base,d,eq,_,a,read⟩ := held valid
    refine ⟨base,eq,fun _ _ => ?_⟩
    rw [read]
    exact ⟨Access.length_step a,some [.word],by simp,Domain.contains_word _,True.intro⟩⟩

private theorem fits {d : Domain} (ok : ∀ w ∈ value, d.contains w) :
    ∃ r ∈ [none,some [d]], fitsReply r (Packet.atom value) := by
  cases value with
  | none => exact ⟨none,by simp,True.intro⟩
  | some x => exact ⟨some [d],by simp,ok x rfl,True.intro⟩

private def words (path : AccessPath) (root : String) (s : State) (idx : Term)
    {q : CheckedProc} (loc : q.code[pc]? = some (.step (.load dst src off) y n)) :
    Result (Via path q pc s root .element [idx]) := do
  let room ← roomFor q dst
  let held ← path.expect s root src .words
  let index ← s.readOperand off idx
  return ⟨_,y,n,some dst,[none,some [.word]],loc,room.down,fun valid => by
    obtain ⟨base,d,eq,ty,v,read⟩ := held.down valid
    refine ⟨base,eq,fun _ _ => ?_⟩
    rw [read]
    cases d <;> try cases ty
    exact ⟨Access.word_step v (index.down valid),fits (fun x _ => Domain.contains_word x)⟩⟩

private def octets (l : ByteLayout) : Domain := ⟨0,l.maxValue,false⟩

private def bytes (path : AccessPath) (root : String) (s : State) (idx : Term)
    {q : CheckedProc} (loc : q.code[pc]? = some (.step (.byteLoad dst src off l) y n)) :
    Result (Via path q pc s root (.fromLayout l) [idx]) := do
  let room ← roomFor q dst
  let held ← path.expect s root src .bytes
  let index ← s.readOperand off idx
  return ⟨_,y,n,some dst,[none,some [octets l]],loc,room.down,fun valid => by
    obtain ⟨base,d,eq,ty,v,read⟩ := held.down valid
    refine ⟨base,eq,fun _ _ => ?_⟩
    rw [read]
    cases d <;> try cases ty
    refine ⟨Access.byte_step v (index.down valid),?_⟩
    simp only [Terms.eval,List.map_cons,List.map_nil,Access.selected]
    apply fits
    intro w val
    rw [Domain.between]; exact ⟨UInt64.zero_le,Access.readPacked_bound val⟩⟩

private def store (path : AccessPath) (root : String) (s : State) (idx x : Term)
    {q : CheckedProc} (loc : q.code[pc]? = some (.step (.byteStore src off val .u8) y n)) :
    Result (Via path q pc s root .store [idx,x]) := do
  let held ← path.expect s root src .bytes
  let index ← s.readOperand off idx
  let word ← s.readOperand val x
  return ⟨_,y,n,none,[none,some []],loc,by simp,fun valid => by
    obtain ⟨base,d,eq,ty,v,read⟩ := held.down valid
    refine ⟨base,eq,fun _ _ => ?_⟩
    rw [read]
    cases d <;> try cases ty
    refine ⟨Access.store_step v (index.down valid) (word.down valid),?_⟩
    simp only [Terms.eval,List.map_cons,List.map_nil,Access.apply,writeByte]
    split
    · exact ⟨some [],by simp,True.intro⟩
    · exact ⟨none,by simp,True.intro⟩⟩

private def readVia (path : AccessPath) (q : CheckedProc) (pc : Nat) (s : State) (root : String) (op : Access) (ts : Terms) :
    Result (Via path q pc s root op ts) :=
  match loc : q.code[pc]?, op, ts with
  | some (.step (.len ..) ..), .length, [] => length path root s loc
  | some (.step (.load ..) ..), .element, [i] => words path root s i loc
  | some (.step (.byteLoad _ _ _ l) ..), k, [i] =>
    if h : Access.fromLayout l = k then h ▸ bytes path root s i loc else .error "different byte layout"
  | some (.step (.byteStore _ _ _ .u8) ..), .store, [i,x] => store path root s i x loc
  | _, _,_ => .error s!"expected operation on '{root}' at PC {pc}"

def read (q : CheckedProc) (pc : Nat) (s : State) (root : String) (op : Access) (ts : Terms) :
    Result (Query q pc s root op ts) :=
  match op,ts with
  | .within k,lo::hi::xs => readVia (.range lo hi) q pc s root k xs
  | k,args => readVia .whole q pc s root k args

end Query

end Vive.Compiler.Correspondence.Lexical
