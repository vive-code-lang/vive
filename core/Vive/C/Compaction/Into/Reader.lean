-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Worker
import Vive.C.Objects.Declarations

/-! Check the typed declarations and every block of a parsed consuming
iterator. The places in the worker are C objects and field lvalues. -/
namespace Vive.C.Compaction.Into
open Scalar (Place Tokens Expr)
open Objects (Variable)

inductive Method where
  | begin_
  | take (back : Bool)
  | count
  | view (iterRef cursorRef : String)
  | recover (worker : String)
  | release
  deriving DecidableEq, Repr

structure Types where
  element : String
  wrapper : String
  copy : Bool
  deriving DecidableEq, Repr

def wrapper (ts : Tokens) (name : String) : Bool :=
  match ts with
  | [.name "typedef",.name "struct",.symbol "{",.name "vv_compact",.name "f0",.symbol ";",
      .symbol "}",.name id,.symbol ";"] => id == name
  | ts => match Objects.Declarations.Parser.form ts with
    | some (.record _ [f],id) => id == name && f.type_ == "vv_compact"
    | _ => false

def pointer (ts : Tokens) (name target : String) : Bool :=
  match ts with
  | [.name "typedef",.name "const",.name t,.symbol "*",.name id,.symbol ";"] => t == target && id == name
  | _ => false

/-- A declaration section can contain multiple typedefs. Semicolons
in the struct's member list stay inside that declaration. -/
def splitDecls (ts : Tokens) (depth : Nat := 0) (rev : Tokens := []) : List Tokens :=
  match ts with
  | [] => []
  | .symbol "{" :: ts => splitDecls ts (depth+1) (.symbol "{" :: rev)
  | .symbol "}" :: ts => splitDecls ts (depth-1) (.symbol "}" :: rev)
  | .symbol ";" :: ts =>
    let acc := .symbol ";" :: rev
    if depth = 0 then acc.reverse :: splitDecls ts 0 [] else splitDecls ts depth acc
  | token :: ts => splitDecls ts depth (token::rev)

def Present (decls : List String) (test : Tokens → Bool) :=
  ∃ s ∈ decls, (Scalar.Lexer.tokenize s).any (fun ts => (splitDecls ts).any test) = true

instance : Decidable (Present ds p) := by unfold Present; infer_instance

def Aliases (decls : List String) (types : Types) : Method → Prop
  | .view r c => Present decls (pointer · r types.wrapper) ∧ Present decls (pointer · c "vv_compact")
  | _ => True

instance : Decidable (Aliases ds t m) := by unfold Aliases; split <;> infer_instance

def Declarations (decls : List String) (types : Types) (method : Method) :=
  Present decls (wrapper · types.wrapper) ∧ Aliases decls types method

instance : Decidable (Declarations ds t m) := by unfold Declarations; infer_instance

def src := Place.deref (.name "a0")
def dst := Place.deref (.name "a1")
def resident := Place.field src "f0"
def initial := Place.field dst "f0"
def tmp := Place.name "s2"
def addr := Place.name "s3"
def count := Place.name "s4"
def zero := Expr.literal .u64 0
def operands : Operands := ⟨tmp,dst⟩

private def pointerTo (type_ name : String) : Variable := ⟨type_,name,true,false⟩
private def local_ (type_ name : String) : Variable := ⟨type_,name,false,false⟩

def params (t : Types) (m : Method) : List Variable :=
  let arg := pointerTo t.wrapper "a0"
  let out := fun ty => pointerTo ty "a1"
  match m with
  | .begin_ => [pointerTo "vv_buffer" "a0",out t.wrapper]
  | .take _ => [arg,out t.element]
  | .count => [arg,out "uint64_t"]
  | .view r _ => [⟨r,"a0",false,true⟩,out "vv_slice"]
  | .recover _ => [arg,out "vv_buffer"]
  | .release => [arg]

def locals : Method → List Variable
  | .view _ p => [local_ "uint64_t" "s2",local_ p "s3"]
  | .release =>
    [local_ "uint64_t" "s1",local_ "vv_buffer" "s2",local_ "vv_compact" "s3",local_ "uint64_t" "s4"]
  | _ => [local_ "vv_compact" "s2"]

def beginBlock : Block := ⟨⟨.start zero,tmp,src⟩,"L1",some "L1"⟩
def takeBlock (t : Types) (back : Bool) : Block :=
  let op := if back then Move.nextBack t.element t.copy else Move.next t.element t.copy
  ⟨⟨op,tmp,dst⟩,"L2",some "L4"⟩
def closeBlock : Block := ⟨⟨.stop false,addr,tmp⟩,"L4",some "L6"⟩
def restoreBlock : Block := ⟨⟨.start zero,addr,tmp⟩,"L6",some "L6"⟩

def blocks (t : Types) (m : Method) : List (String × Instruction) :=
  let read := Instruction.test (.copy tmp resident) "L1" "L1"
  let publish := fun l => Instruction.test (.copy resident tmp) l l
  match m with
  | .begin_ => [("L0",.transfer beginBlock),("L1",.test (.copy initial tmp) "L2" "L2"),("L2",.ret true)]
  | .take back =>
    [("L0",read),("L1",.transfer (takeBlock t back)),("L2",publish "L3"),("L3",.ret true),
     ("L4",publish "L5"),("L5",.ret false)]
  | .count => [("L0",read),("L1",.test (.measure dst tmp) "L2" "L2"),("L2",publish "L3"),("L3",.ret true)]
  | .view .. =>
    [("L0",.test (.borrow addr resident) "L1" "L1"),("L1",.test (.measure tmp (.deref addr)) "L2" "L2"),
     ("L2",.test (.slice dst (.deref addr) zero (.load (.outer tmp)) t.element) "L5" "L7"),
     ("L3",.ret true),("L4",.ret false),("L5",.jump "L6"),("L6",.jump "L3"),("L7",.jump "L8"),("L8",.jump "L4")]
  | .recover fn => [("L0",read),("L1",.invoke fn operands "L2" "L2"),("L2",.ret true)]
  | .release =>
    [("L0",.test (.copy addr resident) "L1" "L1"),("L1",.test (.measure count addr) "L2" "L2"),
     ("L2",.test (.zero count) "L3" "L6"),("L3",.transfer closeBlock),("L4",.test (.release tmp) "L8" "L5"),
     ("L5",.transfer restoreBlock),("L6",.test (.copy resident addr) "L7" "L7"),("L7",.ret false),("L8",.ret true)]

structure Form (w : Worker) (t : Types) (m : Method) : Prop where
  parameters : w.params = params t m
  variables : w.locals = locals m
  entry : w.entry = "L0"
  body : w.blocks = blocks t m

def certify (w : Worker) (t : Types) (m : Method) : Option (PLift (Form w t m)) :=
  if h : w.params = params t m ∧ w.locals = locals m ∧ w.entry = "L0" ∧ w.blocks = blocks t m then
    some ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  else none

theorem Form.fetch (f : Form w t m) : w.fetch label = (blocks t m).lookup label := by
  rw [Scalar.Worker.fetch,f.body]

end Vive.C.Compaction.Into
