import Vive.Values.Optimize.LinearByteFold.Product
import Vive.Values.Optimize.LinearByteFold.Loop

namespace Vive.Values.LinearByteFold

abbrev ReadTable := String → TableSpec → Result (Array UInt64)

/-- The initializer and all folds in this specialization use the same result.
    The prepared batch remains responsible for sharing across specializations. -/
def reader (p : Checked) (materialize : ReadTable) : ReadTable :=
  let entries := p.procs.foldl (init := ({} : Std.HashMap String (Thunk (Result (Array UInt64))))) fun m proc =>
    match proc.decl.tabulate with
    | some spec => if spec.count == 256 then
        m.insert proc.decl.name (Thunk.mk fun _ => materialize proc.decl.name spec)
      else m
    | none => m
  fun name spec => match entries[name]? with
    | some thunk => thunk.get
    | none => materialize name spec

def width := 16

inductive Kernel where
  | products (parameters : Product.Parameters)
  | slices (words : Array UInt64)

def Kernel.usesProducts : Kernel → Bool
  | .products _ => true
  | .slices _ => false

def Kernel.ofWords? (words : Array UInt64) : Option Kernel := do
  guard (words.size == 256 && words.all (· ≤ 0xffffffff))
  let table : Table := fun byte => words[byte.toNat]!.toUInt32.toBitVec
  let ⟨linear⟩ ← certify? table
  if let some cert := Product.select? table linear then return .products cert.val
  -- Row j contains the contribution of a byte with j bytes to its right.
  let mut row := words.map fun word => word.toUInt32.toBitVec
  let mut result := Array.emptyWithCapacity (width * 256)
  for _ in [:width] do
    result := result ++ row.map (fun word => word.toNat.toUInt64)
    row := row.map fun word => step table word 0
  return .slices result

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

private def Source.kernel? (p : Checked) (read : ReadTable) (prepared : PreparedKernels) : Source → Option Kernel
  | .literal table => Kernel.ofWords? table.words
  | .call name => do
    let proc ← p.findProc? name
    match proc.decl.tabulate with
    | some spec =>
      guard (spec.count == 256)
      let words ← (read name spec).toOption
      match prepared spec with
      | some known => known.forWords words
      | none => Kernel.ofWords? words
    | none =>
      guard (proc.decl.foreignSymbol.isNone && proc.decl.args.length == 1)
      let .step (.lookup 0 table) yes _ ← proc.code[0]? | none
      let .ret true ← proc.code[yes]? | none
      Kernel.ofWords? table.words

structure Plan extends Loop where
  kernel : Kernel

def plans (p : Checked) (read : ReadTable) (prepared : PreparedKernels)
    (proc : CheckedProc) (code : List (Instr × Nat)) : List Plan :=
  code.filterMap fun (ins, pc) => do
    match ins with
    | .step (.cmp .eq ..) .. | .step (.cmp .lt ..) .. | .step (.byteLoad _ _ _ .u8) .. => pure ()
    | _ => none
    let loop ← find? proc pc
    return ⟨loop, ← loop.source.kernel? p read prepared⟩

end Vive.Values.LinearByteFold
