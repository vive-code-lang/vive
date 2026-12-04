-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Parser
import Vive.C.Callback.Workers.Frame

/-! Execute the complete parsed worker graph. Calls transfer their bound cells into fresh frames and restore the suspended frame before taking the actual selected label. An unparsed leaf needs a supplied interpretation with the observed signature. The independent call journal includes each such request and reply. -/
namespace Vive.C.Callback.Workers

abbrev Step W V := Code → String → Store W V → Option (Answer W V)

def start (k : Step W V) (w : Code) (modes_ : List Mode) (args : Slots W V) :=
  if w.modes == modes_ && width modes_ == args.length then k w w.syntax_.entry (init args) else none

def lookup (p : Program) (h : Host W V) (k : Step W V) (site : Call) (args : Slots W V) : Option (Answer W V) :=
  let params := site.args.map Actual.mode
  match find p site.symbol with
  | some w => start k w params args
  | none => (h site.symbol params args).map (Answer.host site.symbol args)

def call (p : Program) (h : Host W V) (k : Step W V) (site : Call) (w : Code) (s : Store W V) : Option (Answer W V) :=
  if isolated s site.passing then do
    let params ← pass s site.passing
    let result_ ← lookup p h k site params
    let state ← retain s site.passing result_.returned.slots
    let out ← k w (site.exit result_.returned.status) state
    return result_.join out
  else none

def step (p : Program) (h : Host W V) (a : Algebra W V) (k : Step W V) (w : Code) (label : String)
    (s : Store W V) : Option (Answer W V) := do
  match ← w.syntax_.fetch label with
  | .ret status => return ⟨⟨status,gather s (width w.modes)⟩,[]⟩
  | .set writes l => k w l (←assign a s writes)
  | .borrow dst src next => k w next (put s dst (.loan src))
  | .head dst view yes no =>
    if ← branch a s .le (.length view) (.word 0) then k w no s else k w yes (put s dst (.loan (view+1)))
  | .branch pred x y yes no => k w (if ←branch a s pred x y then yes else no) s
  | .extract i tag dst yes no =>
    let (l,r) ← extract a s i tag dst yes no
    k w l r
  | .call c => call p h k c w s
  | .fork _ => none

/-- Fuel bounds the depth of the derivation. A completed run
    extends to every larger depth. -/
def run (p : Program) (h : Host W V) (a : Algebra W V) : Nat → Step W V
  | 0 => fun _ _ _ => none
  | n+1 => step p h a (run p h a n)

def exec (p : Program) (h : Host W V) (a : Algebra W V) (fuel : Nat) (sym : String)
    (modes_ : List Mode) (args : Slots W V) := do
  start (run p h a fuel) (←find p sym) modes_ args

def invoke (u : TranslationUnit) (h : Host UInt64 Views.Descriptor) (n : Nat) (name : String) (params : List Mode)
    (xs : Slots UInt64 Views.Descriptor) := exec (program u) h concrete n name params xs

end Vive.C.Callback.Workers
