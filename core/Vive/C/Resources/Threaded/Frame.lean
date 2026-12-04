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
  deriving DecidableEq,Repr

def Mode.kind : Mode → Kind
  | .dense => .buffer
  | .sparse => .slots

structure Resident where
  data : Option Address
  len : Nat
  cap : Nat
  mode : Mode
  deriving DecidableEq,Repr

def Resident.enter (m : Mode) (s : Storage) (parent : Option Address) (route : Nat) : Resident :=
  match m with
  | .dense => ⟨parent,s.len,route,m⟩
  | .sparse => ⟨parent,route,if s.len = 0 then 0 else s.capacity,m⟩

def Resident.bits (r : Resident) (phase : Phase) :=
  match r.mode,phase with
  | .dense,_ => List.replicate r.len true
  | .sparse,.slots _ flags => flags.take r.cap
  | _,_ => []

theorem Resident.members (m : Mode) (s : Storage) (k : s.kind = m.kind) :
    (Resident.enter m s up ticket).bits s.phase = s.mask := by
  cases h : s.phase <;> cases m <;> simp [Storage.kind,Phase.kind,Mode.kind,h] at k
  · simp [bits,enter,Storage.mask,h]
  · by_cases e : s.len = 0 <;> simp [bits,enter,Storage.mask,h,e]

def Resident.pick (r : Resident) (index : Nat) : Resident :=
  match r.mode with
  | .dense => {r with len := index}
  | .sparse => {r with cap := index}

def Resident.index (r : Resident) := match r.mode with
  | .dense => r.len
  | .sparse => r.cap

def Resident.ticket (r : Resident) := match r.mode with
  | .dense => r.cap
  | .sparse => r.len

structure Return where
  child : Address
  parent : Option Address
  route : Nat
  deriving DecidableEq,Repr

def Resident.leave (r : Resident) (child : Address) := Return.mk child r.data r.ticket

def Resident.restore (r : Resident) (s : Storage) (base : Address) :=
  {s with pointer := base.block, len := r.len, capacity := r.cap}

@[simp] theorem Resident.index_pick (r : Resident) (index : Nat) : (r.pick index).index = index := by
  cases r with | mk p l c m => cases m <;> rfl

@[simp] theorem Resident.back (m : Mode) (s : Storage) (child : Address) (parent : Option Address)
    (route index : Nat) :
    ((Resident.enter m s parent route).pick index).leave child = ⟨child,parent,route⟩ := by
  cases m <;> rfl

structure Site where
  elem : String
  field : Nat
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
  let base ← restore g done.child site.elem parent.index site.field
  return ⟨frame,base,parent.index,pc⟩

theorem resume_site (g : Geometry) (stack : Address → Option Resident) (site : Site) (dispatch : List Nat)
    (saved : Resident) (code : dispatch[site.ticket]? = some site.pc) (data : stack frame = some (saved.pick index)) :
    resume g stack dispatch site
        ⟨member g base site.elem index site.field,some frame,site.ticket⟩ =
      some ⟨frame,base,index,site.pc⟩ := by
  simp [resume,data,code,guard,restoration]

end Vive.C.Resources.Threaded
