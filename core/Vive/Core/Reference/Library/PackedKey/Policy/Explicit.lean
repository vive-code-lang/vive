-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Erase.Read

/-! A caller can lend the empty policy record in slot one. Check the
    same digest, comparison and probe as for an implicit packed query. -/
namespace Vive.Core.Reference.Library.PackedKey.Policy
open Adapter

private def pass (policy : α) (f : Array α) :=
  (f.extract 0 1).push policy ++ f.extract 1 f.size

private def includePolicy (c : Call) :=
  {c with args:=pass loan c.args,out:=pass loan c.out}

def spec (remove : Bool) (x : Probe.Input) : Call :=
  includePolicy (if remove then Erase.spec true x else Borrow.spec .pair x)

private def policy : Symbol W (Payload W D) := .object (.ref (.tuple []))

private theorem slots (e : Env W (Payload W D)) (s : Structured W D) (exact_ : e.value policy=loan) :
    e.slots (pass policy s)=pass loan (e.slots s) := by
  simp only [Env.slots,pass,Array.map_append,Array.map_push,Array.map_extract,Array.size_map,exact_]

private def lend (base : Cases (call : Probe.Input → Call) Bool W (Payload W D) p)
    (exact_ : ∀ b x, (base.world b x).value policy=loan) :
    Cases (includePolicy ∘ call) Bool W (Payload W D) p :=
  {base with
    pattern:=fun b=>let f:=base.pattern b; {f with args:=pass policy f.args,out:=pass policy f.out}
    meaning:=fun b x=>by
      rw [Function.comp_apply,←base.meaning b x]
      simp only [Pattern.eval,includePolicy,slots _ _ (exact_ b x)] }

def certify? [DecidableEq Instr] (take : Bool) (p : Checked) (q : CheckedProc) : Option (Implementation (spec take) p q) :=
  match take with
  | false => (lend (Borrow.paths .pair p) (fun _ _=>rfl)).certify? q
  | true => (lend (Erase.paths true p) (fun _ _=>rfl)).certify? q

end Vive.Core.Reference.Library.PackedKey.Policy
