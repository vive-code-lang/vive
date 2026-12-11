-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Rules
import Vive.Core.Typing
import Vive.Certification
import Vive.Certification.Traversal

namespace Vive.Core.Native.ObjectC.Machine
open C.Objects.Machine (Code Block)
open Reference (VacantLocals)

/-- A Core view is carried by a const or mutable byte descriptor
    independently of its logical stride. -/
def declaration (ty : Ty) (name : String) := match ty.byteCarrier with
  | .bytes | .view false _ => name == "vv_bytes"
  | .mutbytes | .view true _ => name == "vv_mutbytes"
  | .slice _ => name == "vv_slice"
  | .array .. | .named .. | .ref .. => (C.Objects.Storage.named name).isNone
  | t => (stage (.scalar t)).any fun k => decide (C.Objects.Storage.named name = some (representedAs k name))

def writable (vars : C.Objects.Machine.Vars) : C.Scalar.Place → Bool
  | .field p _ => writable vars p
  | p => ((C.Objects.Machine.index vars p).bind (vars[·]?)).any fun v => !v.constant

def writes (vs : C.Objects.Machine.Vars) : Block → Bool
  | .ret .. | .jump .. | .branch .. => true
  | .assign p .. | .equal p .. | .byte _ {action := .load p, ..} |
    .object (.fill p ..) | .object (.window p ..) | .object (.project p ..) | .object (.read p ..) => writable vs p
  | .object (.write _ g ..) => C.Objects.Machine.kind vs g.view == some "vv_mutbytes"
  | .packed t => match t.action with
    | .load p => writable vs p
    | .store _ => C.Objects.Machine.kind vs t.view == some "vv_mutbytes"
  | .fragment f => f.body.all fun action => match action with
    | .assign (.outer p) _ | .overflow _ _ _ (.outer p) _ => writable vs p
    | _ => true
  | .byte _ t => C.Objects.Machine.kind vs t.view == some "vv_mutbytes"

def declarations (q : CheckedProc) (c : Code) :=
  let vars := c.worker.vars
  decide ((vars.map (·.name)).Nodup) && (q.decl.slots.drop vars.length).all (·.placeHome.isSome) &&
    (q.decl.slots.zip vars).all (fun (s,v) => declaration s.ty v.ty) &&
    c.blocks.all (fun (_,b) => b.all (writes vars))

def layout (q : CheckedProc) (c : Code) :=
  c.worker.entry = C.label 0 ∧ q.decl.args.length = c.worker.params.length ∧
    VacantLocals q q.decl.locals.length ∧ q.decl.nativeLeaf.isNone ∧ declarations q c ∧ c.worker.locals.length ≤ q.decl.locals.length

instance : Decidable (layout q c) := by unfold layout; infer_instance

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
