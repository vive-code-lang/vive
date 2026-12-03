-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-! The signature of a native word frame names its external symbol and
    records each declared position on entry and both ordinary exits. -/
namespace Vive.Compiler.Correspondence.Lexical
structure WordRole where
  entry : Bool
  yes : Bool
  no : Bool
  deriving Repr, DecidableEq, Inhabited

def WordRole.live (f : WordRole) (ok : Bool) := if ok then f.yes else f.no

def WordRole.ofProc (p : Core.Proc) : List WordRole :=
  p.args.map fun x => ⟨x.live,p.yes.contains x.name,p.no.contains x.name⟩

structure HostFrame where
  symbol : String
  formals : List WordRole
  deriving Repr, DecidableEq, Inhabited

def HostFrame.identify (p : Core.Proc) : Option HostFrame :=
  match p.nativeLeaf with
  | some (.external symbol) => if p.args.all (·.ty == .word) then some ⟨symbol,WordRole.ofProc p⟩ else none
  | _ => none

theorem HostFrame.leaf (h : HostFrame.identify q = some f) : q.nativeLeaf = some (.external f.symbol) := by
  unfold identify at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  assumption

end Vive.Compiler.Correspondence.Lexical
