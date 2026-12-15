import Vive.Core.Optimize.LinearByteFold.Transition
import Vive.Core.TableReader

namespace Vive.Core.LinearByteFold

/-- Share an initializer between emission and every fold that uses it.
    Only a fold forces the derived kernel. A batch may already have certified it. -/
structure LocalTables where
  private graph : Checked
  private materialize : TableReader
  private entries : Thunk (Std.HashMap String (Thunk (Result TableRows)))

def LocalTables.prepare (graph : Checked) (materialize : TableReader) : LocalTables where
  graph := graph
  materialize := materialize
  entries := Thunk.mk fun _ => graph.procs.foldl (init := {}) fun m proc =>
    match proc.decl.tabulate with
    | some spec => if spec.count == 256 && spec.width.isSome then
        m.insert proc.decl.name (Thunk.mk fun _ => materialize proc.decl.name spec)
      else m
    | none => m

def LocalTables.read (tables : LocalTables) : TableReader := fun name spec =>
  match tables.entries.get[name]? with
  | some entry => entry.get
  | none => tables.materialize name spec

private def Source.kernel? (tables : LocalTables) : Source → Option Kernel
  | .literal table => Kernel.ofWords? table.words
  | .call name => do
    if let some entry := tables.entries.get[name]? then
      let rows ← entry.get.toOption
      return ← rows.kernel.get
    let proc ← tables.graph.findProc? name
    guard (proc.decl.tabulate.isNone && proc.decl.nativeLeaf.isNone && proc.decl.args.length == 1)
    let .step (.lookup 0 table) yes _ ← proc.code[0]? | none
    let .ret true ← proc.code[yes]? | none
    Kernel.ofWords? table.words

def planAt? (effects : EffectPlan) (tables : LocalTables)
    (proc : CheckedProc) (info : Loops.Info proc) (region : Loops.Region) (live : Thunk (Array Nat)) (derive : Bool) : Option Plan := do
  let (loop,cap) ← match find? proc region.header with
    | some loop => pure (loop,0xffffffffffffffff)
    | none => do
      guard derive
      let #[child] := region.children | none
      let inner ← info.atHeader? child
      let derived ← Transition.find? effects proc region inner live
      pure (derived.toLoop,derived.cap)
  return ⟨loop, ← loop.source.kernel? tables, cap⟩

end Vive.Core.LinearByteFold
