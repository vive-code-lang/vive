import Vive.Core.Optimize.LinearByteFold.Recurrence
import Vive.Core.Optimize.LinearByteFold.Transition
import Vive.Core.TableReader

namespace Vive.Core.LinearByteFold

def Kernel.ofWords? (words : Array UInt64) : Option Kernel := do
  guard (words.size == 256 && words.all (· ≤ 0xffffffff))
  let table : Table := fun byte => words[byte.toNat]!.toUInt32.toBitVec
  let _ ← certify? table
  -- Row j contains the contribution of a byte with j bytes to its right.
  let mut row := words.map fun word => word.toUInt32.toBitVec
  let mut result := Array.emptyWithCapacity (width * 256)
  for _ in [:width] do
    result := result ++ row.map (fun word => word.toNat.toUInt64)
    row := row.map fun word => step table word 0
  return result

structure Analysis where
  private mk ::
  words : Array UInt64
  kernel : Option Kernel
  valid : kernel = Kernel.ofWords? words

def Analysis.ofWords (words : Array UInt64) : Analysis := ⟨words,Kernel.ofWords? words,rfl⟩

def Analysis.forWords (a : Analysis) (words : Array UInt64) : Option Kernel :=
  if words == a.words then a.kernel else Kernel.ofWords? words

theorem Analysis.forWords_eq (a : Analysis) (words : Array UInt64) :
    a.forWords words = Kernel.ofWords? words := by
  unfold forWords
  split
  · rename_i h
    rw [beq_iff_eq.mp h]
    exact a.valid
  · rfl

abbrev PreparedKernels := TableSpec → Option Analysis

private structure Entry where
  words : Thunk (Result (Array UInt64))
  kernel : Thunk (Option Kernel)

-- Keep the row thunk opaque so its initializer stays shared with emission.
@[noinline] private def Entry.prepare (words : Thunk (Result (Array UInt64)))
    (spec : TableSpec) (prepared : PreparedKernels) : Entry :=
  let kernel := Thunk.mk fun _ => do
    guard spec.width.isSome
    let rows ← words.get.toOption
    match prepared spec with
    | some known => known.forWords rows
    | none => Kernel.ofWords? rows
  ⟨words,kernel⟩

/-- Share an initializer between emission and every fold that uses it.
    Only a fold forces the derived kernel. A batch may already have certified it. -/
structure LocalTables where
  private graph : Checked
  private materialize : TableReader
  private entries : Thunk (Std.HashMap String Entry)

def LocalTables.prepare (graph : Checked) (materialize : TableReader) (prepared : PreparedKernels) : LocalTables where
  graph := graph
  materialize := materialize
  entries := Thunk.mk fun _ => graph.procs.foldl (init := {}) fun m proc =>
    match proc.decl.tabulate with
    | some spec => if spec.count == 256 then
        let words := Thunk.mk fun _ => materialize proc.decl.name spec
        m.insert proc.decl.name (Entry.prepare words spec prepared)
      else m
    | none => m

def LocalTables.words (tables : LocalTables) : TableReader := fun name spec =>
  match tables.entries.get[name]? with
  | some entry => entry.words.get
  | none => tables.materialize name spec

private def Source.kernel? (tables : LocalTables) : Source → Option Kernel
  | .literal table => Kernel.ofWords? table.words
  | .call name => do
    if let some entry := tables.entries.get[name]? then return ← entry.kernel.get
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
