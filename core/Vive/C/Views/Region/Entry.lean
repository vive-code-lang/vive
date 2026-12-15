-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Dispatch
import Vive.C.Scalar.Target.Unit

/-! Each arithmetic reader binds its helpers and decision to the
same enclosing worker signature and retains the original text. -/

namespace Vive.C.Views.Region

variable {α : Type} {valid : α → Prop}

abbrev Reader (valid : α → Prop) := Sections → Vars → Option {k // valid k}

variable {read : Reader valid}

structure Binding (read : Reader valid) (text : String) where
  sections : Sections
  symbol : String
  params : Vars
  kernel : α
  shape : valid kernel
  exact_ : sections.source = text
  header : Parser.signature sections.header = some (symbol,params)
  parsed : read sections params = some ⟨kernel,shape⟩

def Binding.ordinary (b : Binding read text) := b.sections.ordinary

def binding (read : Reader valid) (text : String) : Option (Binding read text) := do
  let ⟨s,eq⟩ ← Parser.sections text
  let ⟨(name,ps),head⟩ ← (Parser.signature s.header).attach
  let ⟨⟨k,ok⟩,body⟩ ← (read s ps).attach
  return ⟨s,name,ps,k,ok,eq,head,body⟩

structure Named (read : Reader valid) (u : TranslationUnit) (sym : String) where
  text : String
  included : text ∈ u.definitions
  binding : Binding read text
  named : binding.symbol = sym

abbrev Named.kernel (e : Named read u sym) := e.binding.kernel

structure Definition (read : Reader valid) (u : TranslationUnit) where
  text : String
  included : text ∈ u.definitions
  parsed : Option (Binding read text)

def definition (read : Reader valid) (u : TranslationUnit) (s : {text // text ∈ u.definitions}) : Definition read u :=
  ⟨s.val,s.property,binding read s.val⟩

def Definition.select (d : Definition read u) (sym : String) : Option (Named read u sym) := do
  let b ← d.parsed
  if h : b.symbol = sym then return ⟨d.text,d.included,b,h⟩
  none

def named (read : Reader valid) (u : TranslationUnit) (sym : String) : Option (Named read u sym) :=
  u.definitions.attach.findSome? fun s => (definition read u s).select sym

def Kernel.accept (k : Kernel) : Option {x // Kernel.Agrees x} :=
  if h : k.Agrees then some ⟨k,h⟩ else none

def reduction : Reader Kernel.Agrees := fun s ps => (Parser.reduction s ps).bind Kernel.accept

abbrev Entry := Named reduction
theorem Entry.agrees (e : Entry u sym) : e.kernel.Agrees := e.binding.shape
def locate := named reduction

end Vive.C.Views.Region
