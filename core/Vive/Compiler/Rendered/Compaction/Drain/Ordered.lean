-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Compaction.Drain.Product
import Vive.Compiler.Optimization.Intervals.Program

/-! A private reversal may omit the first comparison when its caller
already orders the endpoints. Recover that fact independently in the
source graph and the selected graph. Record an unentered helper
explicitly when the entry has no call path to it. -/
namespace Vive.Compiler.Rendered.Compaction.Drain
open Core Core.Reference Compiler.Optimization
variable {l : Native.Lowering} {out : Emitted l}

inductive Domain where
  | ordered | unused
  deriving DecidableEq

def domain (g : Checked) (root : String) (q : CheckedProc) : Option Domain :=
  match Intervals.Program.facts g root .unrestricted q 0 with
  | none => some .unused
  | some facts => if Intervals.choose facts .le (.reg 1) (.reg 2) = some true then some .ordered else none

theorem entered (classified : domain g root q = some d) (entry : g.findProc? root = some caller)
    (path : Provider.Arrival g policy (Assumptions.unrestricted.grant g) caller initial q start) :
    d = .ordered ∧ ∀ i j, readArg start (.reg 1) = .ok i → readArg start (.reg 2) = .ok j → i.toNat ≤ j.toNat := by
  obtain ⟨fs,seen,valid⟩ := Intervals.Program.visit entry path .entry
  simp only [domain,seen] at classified
  split at classified
  · rename_i passes
    refine ⟨(Option.some.inj classified).symm,fun i j x y => ?_⟩
    have yes := valid.choose passes x y
    simpa [IR.Cmp.eval,UInt64.le_iff_toNat_le] using yes
  · cases classified

structure Specialized (g : Checked) (l : Native.Lowering) (root name : String) where
  image : Image g l name true
  reverse_ : image.input.kind = .reverse
  proc : CheckedProc
  selected : l.graph.findProc? name = some proc
  initial : Domain
  source : domain g root image.input.proc = some initial
  final_ : Domain
  native_ : domain l.graph root proc = some final_

def specialized (idx : Index out) (g : Checked) (root name : String) : Option (Specialized g l root name) := do
  let src ← source g name
  guard (src.kind = .reverse)
  let im ← read idx src true
  if h : im.input.kind = .reverse then
    match t : l.graph.findProc? name,s : domain g root im.input.proc with
    | some q,some d =>
      match c : domain l.graph root q with
      | some b => some ⟨im,h,q,t,d,s,b,c⟩
      | none => none
    | _,_ => none
  else none

inductive Case (g : Checked) (l : Native.Lowering) (root name : String) where
  | ordinary (im : Image g l name)
  | ordered (im : Specialized g l root name)

def qualify (idx : Index out) (g : Checked) (root name : String) : Option (Case g l root name) :=
  ((source g name).bind (read idx ·)).map .ordinary <|> (specialized idx g root name).map .ordered

def casesFor (idx : Index out) (g : Checked) (root : String) (names : List String) : List (Σ n,Case g l root n) :=
  names.filterMap fun n => do return ⟨n,← qualify idx g root n⟩

end Vive.Compiler.Rendered.Compaction.Drain
