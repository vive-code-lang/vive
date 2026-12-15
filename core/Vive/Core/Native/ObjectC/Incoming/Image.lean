-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Incoming.Ordinary
import Vive.Core.Native.ObjectC.Incoming.Rule
import Vive.Core.Native.ObjectC.Group.Image

namespace Vive.Core.Native.ObjectC.Incoming
open C.Objects.Group (Statement)
open C.Objects.Machine (Code)
open C.Objects.Declarations (Registry)

def permits (ctx : Machine.Scope) (p : Checked) (q : CheckedProc) : Instr → Prop
  | .step op .. => Allowed ctx p q op
  | _ => True
instance : Decidable (permits ctx p q ins) := by unfold permits; split <;> infer_instance

inductive At (p : Checked) (q : CheckedProc) (pc : Nat) (ctx : Machine.Scope) (reg : Registry) : Instr → Statement → Prop where
  | atom (match_ : Machine.Rule q pc ctx ins b) (valid : permits ctx p q ins) : At p q pc ctx reg ins (.atom b)
  | member (valid : Partition.Rule ctx [] pc [] (.scalar d (.project i field)) y (.product move next)) :
      At p q pc ctx reg (.step (.scalar d (.project i field)) y n) (.product move next)
  | local_ (valid : Rule reg ctx op (C.label y) (C.label n) b)
      (hit : unchecked b → Group.knownBorrow q (ElementCheck.sites q) pc op) : At p q pc ctx reg (.step op y n) (.local_ b)

private def reader (p : Checked) (q : CheckedProc) (analysis : ScalarC.Workers.Bounds q) (cells : Group.CellSites q) (pc : Nat)
    (ctx : Machine.Scope) (reg : Registry) : (i : Instr) → (b : Statement) → Option (PLift (At p q pc ctx reg i b))
  | i,.atom b => do
    if h : permits ctx p q i then
      let known ← Machine.rule analysis pc ctx i b
      return ⟨.atom known.down h⟩
    none
  | .step (.scalar d (.project i field)) y _,.product move next => do
    let known ← Partition.check ctx [] pc [] y (.scalar d (.project i field)) (.product move next)
    return ⟨.member known.down⟩
  | .step op y n,.local_ block => do
    let known ← localRule reg ctx (C.label y) (C.label n) op block
    if h : unchecked block → Group.knownBorrow q cells.get.val pc op then
      return ⟨.local_ known.down (cells.get.property ▸ h)⟩
    none
  | _,_ => none

def Site (p : Checked) (q : CheckedProc) (c : Code) (pc : Nat) :=
  ∃ i b, q.code[pc]? = some i ∧ C.Objects.Group.lookup c (C.label pc) = some b ∧
    At p q pc (scope q p.records c) c.registry i b

private def check (p : Checked) (q : CheckedProc) (analysis : ScalarC.Workers.Bounds q) (cells : Group.CellSites q) (c : Code)
    (ctx : Machine.Scope) (exact : ctx = scope q p.records c) (pc : Nat) : Certification.Result (PLift (Site p q c pc)) :=
  match read : q.code[pc]?, found : C.Objects.Group.lookup c (C.label pc) with
  | some i,some block =>
    match reader p q analysis cells pc ctx c.registry i block with
    | some ok => .ok ⟨⟨i,block,read,found,exact ▸ ok.down⟩⟩
    | none => .error ⟨q.decl.name,some pc,"incompatible C action on incoming slice"⟩
  | _,_ => .error ⟨q.decl.name,some pc,"unrecognized C action in incoming slice worker"⟩

structure Image (p : Checked) (root symbol : String) (u : C.TranslationUnit) where
  proc : CheckedProc
  named : p.findProc? root = some proc
  worker : Code
  parsed : C.Objects.Machine.parse u symbol = some worker
  entry : Machine.layout proc worker
  types : Machine.Declared p.records proc worker (C.Mapped.Body.products u.declarations)
  records : Group.represented p.records
  code : ∀ pc ∈ List.range proc.code.size, Site p proc worker pc

abbrev Image.scope (im : Image p root sym u) := Incoming.scope im.proc p.records im.worker

theorem Image.site (im : Image p root sym u) (read : im.proc.code[pc]? = some ins) :
    ∃ b, C.Objects.Group.lookup im.worker (C.label pc) = some b ∧ At p im.proc pc im.scope im.worker.registry ins b := by
  obtain ⟨_,b,got,here,ok⟩ := im.code pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp read).1)
  cases Option.some.inj (got.symm.trans read)
  exact ⟨b,here,ok⟩

def inspect (p : Checked) (root sym : String) (u : C.TranslationUnit) : Certification.Result (Image p root sym u) := do
  match named : p.findProc? root, parsed : C.Objects.Machine.parse u sym with
  | some q,some w =>
    if h : Machine.layout q w ∧ Group.represented p.records then
      let types ← Machine.types p.records q w (.mk fun _ => C.Mapped.Body.products u.declarations)
      let cells : Group.CellSites q := .mk fun _ => ⟨ElementCheck.sites q,rfl⟩
      let code ← Certification.all (check p q (ScalarC.Workers.bounds q) cells w _ rfl) (List.range q.code.size)
      return ⟨q,named,w,parsed,h.1,types.down,h.2,code.down⟩
    throw ⟨root,none,"invalid incoming worker signature or records"⟩
  | _,_ => throw ⟨root,none,"missing incoming slice worker"⟩

end Vive.Core.Native.ObjectC.Incoming
