-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Division
import Vive.Core.Native.ObjectC.Group.Singles
import Vive.Core.Native.ObjectC.Machine.Declarations

namespace Vive.Core.Native.ObjectC.Machine
open C.Objects.Machine (Code Block)
open ScalarC.Workers (Bounds)

inductive Clause (p : Checked) (q : CheckedProc) (pc : Nat) (s : Scope) : Instr → Block → Prop where
  | ordinary (ok : Rule q pc s i b) : Clause p q pc s i b
  | divides {words : Bounds q} (ok : Group.Divides words pc s d k x z y n f) :
      Clause p q pc s (.step (.divmod d k x z) y n) (.fragment f)
  | single (found : p.findProc? root = some q) (plan : ViewC.Group.AccessPlan p root q)
      (ok : Group.permitted plan s pc b y n op) : Clause p q pc s (.step op y n) b

private def clause (found : p.findProc? root = some q) (words : Bounds q) (plan : Thunk (ViewC.Group.AccessPlan p root q))
    (pc : Nat) (s : Scope) : (i : Instr) → (b : Block) → Option (PLift (Clause p q pc s i b))
  | .step (.divmod d k x z) y n, .fragment f => do
    let valid ← Group.division words pc s d k x z y n f
    return ⟨.divides valid.down⟩
  | i,b => do
    if let some ok := rule words pc s i b then return ⟨.ordinary ok.down⟩
    let .step op y n := i | none
    if ok : Group.permitted plan.get s pc b y n op then some ⟨.single found plan.get ok⟩ else none

def At (s : Scope) (p : Checked) (q : CheckedProc) (c : Code) (pc : Nat) :=
  ∃ i b, q.code[pc]? = some i ∧ c.fetch (C.label pc) = some b ∧ Clause p q pc s i b

private def check (named : p.findProc? root = some q) (words : Bounds q) (plan : Thunk (ViewC.Group.AccessPlan p root q))
    (s : Scope) (c : Code) (pc : Nat) : Certification.Result (PLift (At s p q c pc)) :=
  match read : q.code[pc]?, found : c.fetch (C.label pc) with
  | some i,some block =>
    match clause named words plan pc s i block with
    | some ok => .ok ⟨⟨i,block,read,found,ok.down⟩⟩
    | none => .error ⟨q.decl.name,some pc,"C block differs from the selected instruction"⟩
  | _,_ => .error ⟨q.decl.name,some pc,"missing instruction or unrecognized C block"⟩

def Instructions (q : CheckedProc) (p : Checked) (w : Code) :=
  ∀ pc ∈ List.range q.code.size, At (scope q p.records w) p q w pc

def instructions (named : p.findProc? root = some q) (w : Code) : Certification.Result (PLift (Instructions q p w)) :=
  let words := ScalarC.Workers.bounds q
  let plan := Thunk.mk fun _ => (ViewC.Group.accessContext p root).plan words
  Certification.all (check named words plan (scope q p.records w) w) (List.range q.code.size)

structure Body (q : CheckedProc) (p : Checked) (w : Code) : Prop where
  entry : layout q w
  code : Instructions q p w

theorem Instructions.site (body : Instructions q p w) (fetch : q.code[pc]? = some ins) :
    ∃ b, w.fetch (C.label pc) = some b ∧ Clause p q pc (scope q p.records w) ins b := by
  obtain ⟨_,b,got,here,ok⟩ := body pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp fetch).1)
  cases Option.some.inj (got.symm.trans fetch)
  exact ⟨b,here,ok⟩

def validate (named : p.findProc? root = some q) (w : Code) : Certification.Result (PLift (Body q p w)) := do
  if h : layout q w then
    let actual ← instructions named w
    return ⟨⟨h,actual.down⟩⟩
  else throw ⟨q.decl.name,none,"C worker entry or local declarations differ"⟩

structure Image (p : Checked) (root symbol : String) (u : C.TranslationUnit) where
  proc : CheckedProc
  named : p.findProc? root = some proc
  worker : Code
  parsed : C.Objects.Machine.parse u symbol = some worker
  fits : Body proc p worker

def inspect (p : Checked) (root symbol : String) (u : C.TranslationUnit) : Certification.Result (Image p root symbol u) := do
  match named : p.findProc? root, parsed : C.Objects.Machine.parse u symbol with
  | some q,some w => return ⟨q,named,w,parsed,(← validate named w).down⟩
  | _,_ => throw ⟨root,none,s!"missing C worker {symbol}"⟩

end Vive.Core.Native.ObjectC.Machine
