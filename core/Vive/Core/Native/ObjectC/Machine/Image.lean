-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Rules
import Vive.Core.Native.ObjectC.Machine.Declarations

namespace Vive.Core.Native.ObjectC.Machine
open C.Objects.Machine (Code)

def At (s : Scope) (q : CheckedProc) (c : Code) (pc : Nat) :=
  ∃ i b, q.code[pc]? = some i ∧ c.fetch (C.label pc) = some b ∧ Rule q pc s i b

private def check (plan : Analysis q) (s : Scope) (c : Code) (pc : Nat) : Certification.Result (PLift (At s q c pc)) :=
  match read : q.code[pc]?, found : c.fetch (C.label pc) with
  | some i,some block =>
    match rule plan pc s i block with
    | some ok => .ok ⟨⟨i,block,read,found,ok.down⟩⟩
    | none => .error ⟨q.decl.name,some pc,"C block differs from the selected instruction"⟩
  | _,_ => .error ⟨q.decl.name,some pc,"missing instruction or unrecognized C block"⟩

def Instructions (q : CheckedProc) (rs : List Record) (w : Code) :=
  ∀ pc ∈ List.range q.code.size, At (scope q rs w) q w pc

def instructions (q : CheckedProc) (rs : List Record) (w : Code) : Certification.Result (PLift (Instructions q rs w)) :=
  Certification.all (check (q := q) {} (scope q rs w) w) (List.range q.code.size)

structure Body (q : CheckedProc) (rs : List Record) (w : Code) : Prop where
  entry : layout q w
  code : Instructions q rs w

theorem Instructions.site (body : Instructions q rs w) (fetch : q.code[pc]? = some ins) :
    ∃ b, w.fetch (C.label pc) = some b ∧ Rule q pc (scope q rs w) ins b := by
  obtain ⟨_,b,got,here,ok⟩ := body pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp fetch).1)
  cases Option.some.inj (got.symm.trans fetch)
  exact ⟨b,here,ok⟩

def validate (q : CheckedProc) (rs : List Record) (w : Code) : Certification.Result (PLift (Body q rs w)) := do
  if h : layout q w then
    let actual ← instructions q rs w
    return ⟨⟨h,actual.down⟩⟩
  else throw ⟨q.decl.name,none,"C worker entry or local declarations differ"⟩

structure Image (p : Checked) (root symbol : String) (u : C.TranslationUnit) where
  proc : CheckedProc
  named : p.findProc? root = some proc
  worker : Code
  parsed : C.Objects.Machine.parse u symbol = some worker
  fits : Body proc p.records worker

def inspect (p : Checked) (root symbol : String) (u : C.TranslationUnit) : Certification.Result (Image p root symbol u) := do
  match named : p.findProc? root, parsed : C.Objects.Machine.parse u symbol with
  | some q,some w => return ⟨q,named,w,parsed,(← validate q p.records w).down⟩
  | _,_ => throw ⟨root,none,s!"missing C worker {symbol}"⟩

end Vive.Core.Native.ObjectC.Machine
