import Std

/-! Typed value procedures specialize at compile time. Native buffers store
    one concrete element layout and own exactly their initialized prefix. -/
namespace Vive.Values

abbrev Result := Except String

inductive Ty where
  | word | owner | var (name : String) | named (name : String) | buf (elem : Ty)
  deriving DecidableEq, BEq, Repr, Inhabited

def Ty.subst (t : Ty) (arg : Option Ty) : Ty := match t with
  | .var _ => arg.getD t
  | .buf e => .buf (e.subst arg)
  | s => s

def Ty.spelling : Ty → String
  | .word => "word" | .owner => "owner" | .var n | .named n => n
  | .buf e => "buffer<" ++ e.spelling ++ ">"

structure Field where
  name : String
  ty : Ty
  deriving Repr, Inhabited
structure Record where
  name : String
  fields : List Field
  deriving Repr, Inhabited
structure Slot extends Field where
  live : Bool := false
  deriving Repr, Inhabited
structure Line where
  location : String
  words : List String
  deriving Repr, Inhabited
structure Proc where
  name : String
  param : Option String
  args : List Slot
  locals : List Slot
  yes : List String
  no : List String
  labels : List (String × Nat)
  body : Array Line
  location : String
  origin : String := ""
  isPrivate : Bool := false
  deriving Repr, Inhabited

def Proc.slots (p : Proc) := p.args ++ p.locals

/-- Both the interpreter and a native scalar export accept host words in
    argument order and return the single output word only on success. -/
def Proc.wordEntryResult (d : Proc) : Result Nat := do
  if d.isPrivate then throw "a private value procedure cannot be a host entry"
  unless d.param.isNone && d.args.all (·.ty == .word) do
    throw "value entry needs a non-generic procedure with only word arguments"
  let [(output,i)] := d.args.zipIdx.filter (fun (s,_) => !s.live) |
    throw "value entry needs exactly one vacant word result"
  unless d.yes.contains output.name do throw "value entry result must be live on success"
  return i

structure Program where
  records : List Record := []
  procs : List Proc := []
  deriving Repr, Inhabited

inductive Arg where | lit (n : UInt64) | reg (i : Nat)
  deriving Repr, Inhabited
inductive Bin where | add | sub | mul | xor | shr
  deriving Repr, Inhabited
inductive Cmp where | eq | lt | le
  deriving Repr, Inhabited
inductive Op where
  | set (dst : Nat) (a : Arg)
  | bin (fn : Bin) (dst : Nat) (a b : Arg)
  | cmp (fn : Cmp) (a b : Arg)
  | move (src dst : Nat)
  | drop (i : Nat)
  | pack (dst : Nat) (fields : List Nat)
  | unpack (src : Nat) (fields : List Nat)
  | alloc (dst : Nat) (size : Arg)
  | store (owner : Nat) (index val : Arg)
  | load (dst owner : Nat) (index : Arg)
  | init (dst : Nat) (capacity : Arg)
  | reserve (buf : Nat) (capacity : Arg)
  | len (dst buf : Nat) | capacity (dst buf : Nat)
  | put (buf elem : Nat) | take (buf elem : Nat)
  | call (name : String) (typeArg : Option Ty) (args : List Nat)
  deriving Repr, Inhabited

/-- Only these operations require the source to name both continuations. -/
def Op.mayFail : Op → Bool
  | .cmp .. | .alloc .. | .store .. | .load .. | .init .. | .reserve ..
  | .put .. | .take .. | .call .. => true
  | _ => false

inductive Instr where
  | step (op : Op) (yes no : Nat) | jump (pc : Nat) | ret (ok : Bool)
  deriving Repr, Inhabited
structure CheckedProc where
  decl : Proc
  code : Array Instr
  deriving Repr, Inhabited
structure Checked where
  records : List Record
  procs : List CheckedProc
  deriving Repr, Inhabited

end Vive.Values
