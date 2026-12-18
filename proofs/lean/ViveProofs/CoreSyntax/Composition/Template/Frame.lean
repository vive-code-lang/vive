-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Immediate
import ViveProofs.CoreSyntax.Composition.Procedure
import ViveProofs.CoreSyntax.Composition.Decision
import ViveProofs.CoreSyntax.Composition.Partition
import ViveProofs.Parser.Family.Assembly.Rebind

/-! A template contributes its operand names to the ordinary physical
    declaration and instruction grammar. The compiler checks the actual
    supplied operands when it prepares the emitted declaration. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Grammar (Rules)

/-- A composed name must stay distinguishable from a grammar literal
    even if its fixed part and its formal together spell that literal. -/
def operand (key : String) := "operand_" ++ Vive.Surface.Frame.Family.unbraced key

def form (ns : Array String) : String → String :=
  let env := Std.HashMap.ofList (ns.toList.map fun n => (n,operand n))
  fun raw => if raw.contains '{' && raw != "!{spawn}" then Vive.Surface.Frame.Substitution.text raw env else raw

def frameWords (ns : Array String) (row : String) := (words false row).map (form ns)

/-- A role header with `= core` uses the same instructions as a physical contract. -/
def Procedure (sg cg : Rules) (path : String) (ns : Array String) (hd : String) (ys : List String) :=
  let rows := ys.map (frameWords ns)
  Ebnf.StorageProc.Block cg (frameWords ns hd) rows ∨
    Grammar.Sentence sg "core-binding" path hd (.mixed (some ns)) ∧ Ebnf.StorageProc.Contents cg rows

def procedure (c : Grammar.Closed sg) (r : Ebnf.Reference md) (path ns hd ys) :
    Decidable (Procedure sg r.rules path ns hd ys) := by
  unfold Procedure
  letI := decidable_of_iff (Ebnf.StorageProc.Form r.rules (frameWords ns hd) (ys.map (frameWords ns))) r.procedureRules.block_iff
  letI := sentence c "core-binding" path hd (.mixed (some ns))
  infer_instance

def Frame (sg cg : Rules) (path : String) (ns : Array String) (p : Part) :=
  (∀ w ∈ Header.refusal (frameWords ns p.head), w.contains '{' = false) ∧
    ((active false p.tail = [] ∧ Method cg (frameWords ns p.head)) ∨
      Ended false p.tail (Procedure sg cg path ns p.head))

def frame (c : Grammar.Closed sg) (r : Ebnf.Reference md) (path ns p) :
    Decidable (Frame sg r.rules path ns p) :=
  letI := method r (frameWords ns p.head)
  letI := ended false p.tail _ (procedure c r path ns p.head)
  inferInstanceAs (Decidable (_ ∧ ((_ ∧ _) ∨ _)))

end ViveProofs.CoreSyntax.Composition.Template
