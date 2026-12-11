import Vive.Core.Optimize.LinearByteFold.Recurrence
import Vive.Core.Optimize.LinearByteFold.Transition
import Vive.Core.TableReader

namespace Vive.Core.LinearByteFold

/-- The folds and emitted initializer share one result per concrete name.
    The prepared batch handles sharing across specializations. -/
structure LocalTables where
  private entries : Thunk (Std.HashMap String (Thunk (Result (Array UInt64))))
  private materialize : TableReader

def LocalTables.prepare (p : Checked) (materialize : TableReader) : LocalTables where
  entries := Thunk.mk fun _ => p.procs.foldl (init := {}) fun m proc =>
    match proc.decl.tabulate with
    | some spec => if spec.count == 256 then
        m.insert proc.decl.name (Thunk.mk fun _ => materialize proc.decl.name spec)
      else m
    | none => m
  materialize := materialize

def LocalTables.words (tables : LocalTables) : TableReader := fun name spec =>
  match tables.entries.get[name]? with
  | some thunk => thunk.get
  | none => tables.materialize name spec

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

private def Source.kernel? (p : Checked) (read : TableReader) (prepared : PreparedKernels) : Source → Option Kernel
  | .literal table => Kernel.ofWords? table.words
  | .call name => do
    let proc ← p.findProc? name
    match proc.decl.tabulate with
    | some spec =>
      guard (spec.width.isSome && spec.count == 256)
      let words ← (read name spec).toOption
      match prepared spec with
      | some known => known.forWords words
      | none => Kernel.ofWords? words
    | none =>
      guard (proc.decl.nativeLeaf.isNone && proc.decl.args.length == 1)
      let .step (.lookup 0 table) yes _ ← proc.code[0]? | none
      let .ret true ← proc.code[yes]? | none
      Kernel.ofWords? table.words

def planAt? (p : Checked) (effects : EffectPlan) (read : TableReader) (prepared : PreparedKernels)
    (proc : CheckedProc) (info : Loops.Info proc) (region : Loops.Region) (live : Thunk (Array Nat)) (derive : Bool) : Option Plan := do
  let (loop,cap) ← match find? proc region.header with
    | some loop => pure (loop,0xffffffffffffffff)
    | none => do
      guard derive
      let #[child] := region.children | none
      let inner ← info.atHeader? child
      let derived ← Transition.find? effects proc region inner live
      pure (derived.toLoop,derived.cap)
  return ⟨loop, ← loop.source.kernel? p read prepared, cap⟩

end Vive.Core.LinearByteFold
