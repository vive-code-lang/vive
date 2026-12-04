-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Address
import Vive.C.Resources.Walk

/-! A recursive C destructor stores its parent pointer and return code
in the consumed descriptor. The remaining counter identifies the
current element on reentry. -/
namespace Vive.C.Resources.Threaded

inductive Mode where
  | dense
  | sparse
  | cell (alias : String) (routes : Nat)
  deriving DecidableEq,Repr

def Mode.kind : Mode → Kind
  | .dense => .buffer
  | .sparse => .slots
  | .cell .. => .buffer

def Mode.cType : Mode → String
  | .cell alias _ => alias
  | m => m.kind.cType

def Mode.isCell : Mode → Bool
  | .cell .. => true
  | _ => false

def Mode.accepts : Mode → Nat → Prop
  | .cell _ routes,code => code < routes ∧ routes < 2^64
  | _,_ => True

def Mode.position : Mode → Nat → Nat
  | .cell ..,_ => 0
  | _,i => i

/-- For a packed cell, data names the provenance of the integer pointer
    in link.word. Returning to this address requires exact recovery of its
    original integer bits after the ticket is removed. -/
structure Resident where
  data : Option Address
  len : Nat
  cap : Nat
  mode : Mode
  link : Link
  deriving DecidableEq,Repr

def Resident.enter (g : Geometry) (m : Mode) (s : Storage) (parent : Option Address) (route : Nat) : Resident :=
  match m with
  | .dense => ⟨parent,s.len,route,m,default⟩
  | .sparse => ⟨parent,route,if s.len = 0 then 0 else s.capacity,m,default⟩

  | .cell _ n => ⟨parent,s.len,0,m,encode n (g.word parent).bits route⟩

def Resident.bits (r : Resident) (phase : Phase) :=
  match r.mode,phase with
  | .dense,_ | .cell ..,_ => List.replicate r.len true
  | .sparse,.slots _ flags => flags.take r.cap
  | _,_ => []

theorem Resident.members (m : Mode) (s : Storage) (k : s.kind = m.kind) :
    (Resident.enter g m s up ticket).bits s.phase = s.mask := by
  cases h : s.phase <;> cases m <;> simp [Storage.kind,Phase.kind,Mode.kind,h] at k
  · simp [bits,enter,Storage.mask,h]
  · simp [bits,enter,Storage.mask,h]
  · by_cases e : s.len = 0 <;> simp [bits,enter,Storage.mask,h,e]

def Resident.pick (r : Resident) (index : Nat) : Resident :=
  match r.mode with
  | .dense => {r with len := index}
  | .sparse => {r with cap := index}
  | .cell .. => r

def Resident.index (r : Resident) := match r.mode with
  | .dense => r.len
  | .sparse => r.cap

  | .cell .. => 0

structure Return where
  child : Address
  parent : Option Address
  route : Nat
  deriving DecidableEq,Repr

def Resident.leave (r : Resident) (g : Geometry) (child : Address) : Return :=
  match r.mode with
  | .cell _ n =>
    let (bits,ticket) := decode n r.link
    let parent := if bits = (g.word r.data).bits then r.data else none
    ⟨child,parent,ticket⟩
  | .dense => ⟨child,r.data,r.cap⟩
  | .sparse => ⟨child,r.data,r.len⟩

def Resident.restore (r : Resident) (s : Storage) (base : Address) :=
  {s with pointer := base.block, len := r.len, capacity := r.cap}

@[simp] theorem Resident.index_pick (r : Resident) (index : Nat) : (r.pick index).index = r.mode.position index := by
  cases r with | mk p l c m _ => cases m <;> rfl

theorem Resident.back (g : Geometry) (m : Mode) (s : Storage) (child : Address) (parent : Option Address)
    (route index : Nat) (ok : m.accepts route) :
    ((Resident.enter g m s parent route).pick index).leave g child = ⟨child,parent,route⟩ := by
  cases m with
  | dense | sparse => rfl
  | cell alias n =>
    have same := recovered (g.word parent) n route ok.1 ok.2
    simp [leave,enter,pick,same]

structure Site where
  elem : String
  path : Path
  target : Nat
  ticket : Nat
  pc : Nat
  deriving DecidableEq,Repr

structure Running where
  frame : Address
  base : Address
  index : Nat
  pc : Nat
  deriving DecidableEq,Repr

/-- The code looks the parent up through the child's data pointer and switches
    on its saved route. Recover base from the child address and the parent's
    live counter. The suspended descriptor contains no copy of base. -/
def resume (g : Geometry) (stack : Address → Option Resident) (dispatch : List Nat)
    (site : Site) (done : Return) : Option Running := do
  let frame ← done.parent
  let parent ← stack frame
  let pc ← dispatch[done.route]?
  guard (pc = site.pc)
  let base ← restore g done.child site.elem parent.index site.path
  return ⟨frame,base,parent.index,pc⟩

theorem resume_site (g : Geometry) (stack : Address → Option Resident) (site : Site) (dispatch : List Nat)
    (saved : Resident) (code : dispatch[site.ticket]? = some site.pc) (usable : saved.mode.position index = index)
    (data : stack frame = some (saved.pick index)) :
    resume g stack dispatch site
        ⟨member g base site.elem index site.path,some frame,site.ticket⟩ =
      some ⟨frame,base,index,site.pc⟩ := by
  simp [resume,data,code,guard,usable,restoration]

end Vive.C.Resources.Threaded
