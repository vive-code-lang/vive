-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Dialogue
import Vive.Compiler.Rendered.Callbacks.Captures
import Vive.Compiler.Rendered.Objects
import Vive.Compiler.Inspect
import Vive.Core.Reference.Provider.Boundary

/-! Connect one parsed native adapter to the foreign declaration and concrete callback selected by the source graph. The adapter’s target and parameter representation are checked against the lowering of that graph. -/
namespace Vive.Compiler.Rendered.Callbacks

open Core
open Vive.C.Callback (Input FormalType Profile)


def formal (m : Native.Module) (d : Proc) (s : Slot) (i : Nat) : FormalType :=
  let value := (m.inputs.getD d.name []).contains i
  ⟨m.layout.ctype s.ty,s.ty.isBorrowed && (!s.ty.isHostBorrow || value),!value⟩

def input (m : Native.Module) (d : Proc) (s : Slot) (i : Nat) : Input :=
  let ty := formal m d s i
  match s.ty.byteCarrier with
  | .bytes => ⟨ty,⟨"uint8_t",true,true⟩,true⟩
  | .mutbytes => ⟨ty,⟨"uint8_t",false,true⟩,true⟩
  | .slice elem => ⟨ty,⟨Native.objectName elem,true,true⟩,true⟩
  | .ref elem => ⟨ty,⟨Native.objectName elem,true,true⟩,false⟩
  | _ => ⟨ty,⟨ty.base,false,false⟩,false⟩

def profile (m : Native.Module) (d : Proc) (width := 1) : Profile :=
  let args := d.args.dropLast.zipIdx
  ⟨m.symbol d.name, (args.take width).map (fun (s,i) => formal m d s i),
    (args.drop width).map (fun (s,i) => input m d s i)⟩

def singleResult (d : Proc) : Prop :=
  d.args.length ≥ 2 ∧ (d.args.dropLast.all (fun s => s.live && d.liveOnExit true s && d.liveOnExit false s)) ∧
    let r := d.args.getLast!
    r.ty = .word ∧ r.live = false ∧ d.liveOnExit true r ∧ !d.liveOnExit false r

instance : Decidable (singleResult d) := by unfold singleResult; infer_instance

structure Binding (p : Checked) (m : Native.Module) (u : C.TranslationUnit) (id : String) where
  provider : CheckedProc
  found : p.findProc? id = some provider
  symbol : String
  external_ : provider.decl.foreignSymbol = some symbol
  target : CheckedProc
  called : Reference.Provider.Callback p provider.decl target
  captured : ReturnsContext p provider.decl target
  outer : singleResult provider.decl
  inner : singleResult target.decl
  image : C.Callback.Image u symbol (profile m provider.decl provider.decl.callbackWidth) (profile m target.decl provider.decl.callbackWidth)

def bind (p : Checked) (m : Native.Module) (u : C.TranslationUnit) (id : String) : Result (Binding p m u id) := do
  match hit : p.findProc? id with
  | none => throw ("missing provider " ++ id)
  | some q =>
    match sym : q.decl.foreignSymbol with
    | none => throw ("expected external provider at " ++ id)
    | some name =>
      let src ← Reference.Provider.certify (Inspect.declarations p) p q
      let .callback k cb _ := src.handler | throw ("expected callback at " ++ id)
      if h : singleResult q.decl ∧ singleResult k.decl then
        let loans ← returnsContext cb
        let img ← C.Callback.inspect u name (profile m q.decl q.decl.callbackWidth) (profile m k.decl q.decl.callbackWidth)
        return ⟨q,hit,name,sym,k,cb,loans.down,h.1,h.2,img⟩
      throw "expected a retained context and a single successful word result"

structure Product (r : Request) (input_ : Checked) (root : String) where
  source : Checked
  selected : Objects.specialize r input_ root = .ok source
  callable : Native.Callable
  prepared : r.prepare source root = .ok callable
  output : C.Export
  emitted : r.emit input_ root = .ok output

def produce (r : Request) (input_ : Checked) (root : String) : Result (Product r input_ root) := do
  match sel : Objects.specialize r input_ root with
  | .error why => .error why
  | .ok p =>
    match call : r.prepare p root with
    | .error why => .error why
    | .ok worker =>
      match out : r.emit input_ root with
      | .error why => .error why
      | .ok product => return ⟨p,sel,worker,call,product,out⟩

def Product.program (p : Product r code root) := p.source.declineAssembly
def Product.module_ (p : Product r code root) := p.callable.lowering.toModule
def Product.bind (p : Product r code root) (id : String) := Callbacks.bind p.program p.module_ p.output.unit id

end Vive.Compiler.Rendered.Callbacks
