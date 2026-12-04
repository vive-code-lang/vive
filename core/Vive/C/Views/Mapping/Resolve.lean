-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.ReadTree

/-! Assemble scalar functions in dependency order and reuse the
    same kernel for every call to a selected function. A worker
    that closes using the current inventory requires no traversal
    of its detached labels. -/
namespace Vive.C.Views.Mapping
variable {find : Program.Resolver}

private inductive Event where
  | visit (name : String)
  | complete (name : String)

private def children (f : Callable) := f.worker.blocks.filterMap fun (_,op) =>
  match op with | .call site => some (Event.visit site.symbol) | _ => none

private def order (cache : Inventory find) (ancestors : List String) (todo : List Event) : Option (Inventory find) :=
  match todo with
  | [] => some cache
  | .complete sym::rest => do
    let k ← assemble cache sym
    order (⟨sym,k⟩::cache) ancestors.tail rest
  | .visit sym::rest => do
    if (find? sym cache).isSome then order cache ancestors rest
    else if ancestors.contains sym then none
    else if let some k := assemble cache sym then order (⟨sym,k⟩::cache) ancestors rest
    else
      let f ← find sym
      let calls := children f
      guard (!calls.isEmpty)
      order cache (sym::ancestors) (calls ++ .complete sym::rest)
partial_fixpoint

def Kernel.resolve (find : Program.Resolver) (sym : String) : Option (Port find sym) :=
  (order (find:=find) [] [] [.visit sym]).bind (find? sym)

end Vive.C.Views.Mapping
