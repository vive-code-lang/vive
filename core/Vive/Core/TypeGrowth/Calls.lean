-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Reader
import Vive.Core.TypeBindings
import Vive.Core.TypeGrowth

/-! Potential specializations of a direct call, before its type arguments are fixed. -/
namespace Vive.Core.TypeGrowth

abbrev Call := String × List Ty

/-- Late-bound implementations can contribute additional parameter arcs. -/
def routes (p : Checked) := p.methods.filter fun (_,row) => !row.receivers.isEmpty || !row.families.isEmpty

/-- An open receiver can supply every type parameter of its constructor. -/
def family (source : Ty) (entry : String × InterfaceImpl) : Call :=
  let (name,impl) := entry
  let args := match source with
    | .named n xs => if n == name then xs else []
    | .var _ => List.replicate impl.params.length source
    | _ => []
  (impl.target,args)

def receiver (source : Ty) (tail : List Ty) (entry : Ty × String) : Option Call :=
  (source.receiverBindings? entry.1).map fun fixed => (entry.2,TypeBindings.substTuple tail fixed)

@[inline] def alternatives (rows : MethodTable) (c : Call) :=
  match rows.lookup c.1, c.2.head? with
  | some row, some source =>
    if (row.targets.lookup c.2).isSome then [] else
      row.families.map (family source) ++ row.receivers.filterMap (receiver source c.2.tail)
  | _,_ => []

@[macro_inline] def addCall (reader : InstanceReader) (caller : String) (edges : List Edge) (call : Call) :
    Result (List Edge) := do
  let callee ← reader.procedure call.1
  return add edges caller call.1 callee.decl.params call.2

end Vive.Core.TypeGrowth

namespace Vive.Core

/-- Parameter constraints from direct and late-bound call sites, in diagnostic order. -/
def Checked.nativeEdges (p : Checked) : Result (List TypeGrowth.Edge) :=
  let reader := p.instanceReader
  let rows := TypeGrowth.routes p
  p.procs.foldlM (init := []) fun edges caller => do
    let sites ← caller.callSites
    sites.foldlM (init := edges) fun edges site => do
      let edges ← TypeGrowth.addCall reader caller.decl.name edges site
      let more := TypeGrowth.alternatives rows site
      if more.isEmpty then return edges
      more.foldlM (init := edges) fun es c => TypeGrowth.addCall reader caller.decl.name es c

def finiteNativeInstantiations (p : Checked) : Result Unit := do
  TypeGrowth.check (← p.nativeEdges)

end Vive.Core
