-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Interface.Spec
import Vive.Language.Program

/-! The permissions a channel, publication or settlement operation
requires and returns on each reachable exit. -/

namespace Vive.Channel

open Protocol (Kind)
open Language (unchanged)

namespace Rights

def both : Rights := ⟨true, true⟩
def sender : Rights := ⟨true, false⟩
def receiver : Rights := ⟨false, true⟩

def has (t : Rights) : Side → Bool | .tx => t.tx | .rx => t.rx
def left (t mask : Rights) : Rights := ⟨t.tx && mask.tx, t.rx && mask.rx⟩
def right (t mask : Rights) : Rights := ⟨t.tx && !mask.tx, t.rx && !mask.rx⟩
def union (l r : Rights) : Rights := ⟨l.tx || r.tx, l.rx || r.rx⟩
def drop (t : Rights) : Side → Rights
  | .tx => {t with tx := false}
  | .rx => {t with rx := false}

end Rights

def rules (kind : Kind) : Language.Rules Rights Op Rights where
  prim
    | .send _ v, t => if t.tx && v.kind == kind then unchanged t else none
    | .recv _ want, t => if t.rx && want == kind then unchanged t else none
    | .close side, t => if t.has side then some (some (t.drop side), none) else none
    | .matches _, t | .wasClosed, t => unchanged t
  split mask t := some (t.left mask, t.right mask)
  join _ l r := some (l.union r)
  fits s t := decide (s = t)

end Vive.Channel

namespace Vive.AtomicLibrary

def rules : Language.Rules Ty Op Unit where
  prim op t := match op, t with
    | .publish _, .writer => some (some .writer, some .writer)
    | .poll, .reader => some (some .granted, some .reader)
    | .read, .granted => some (some .observed, none)
    | _, _ => none
  split _ t := if t = .root then some (.writer, .reader) else none
  join _ l r := if l = .writer ∧ r = .observed then some .observed else none
  fits s t := decide (s = t)

end Vive.AtomicLibrary

namespace Vive.ProtocolLibrary

open Interface.Settlement (Phase api)

abbrev Arms := Option Ty × Option Ty

def arms (o : Interface.Outcomes Phase) : Arms :=
  ((o.after true).map Ty.live, (o.after false).map Ty.live)

def primRule : Op → Ty → Option Arms
  | .invoke a, .live p => (api.rule p a).map arms
  | .finish r, .live p => if api.finish p r then some (some .settled, none) else none
  | .poll, t => Language.unchanged t
  | _, _ => none

/-- The owner moves into the callee or left child. The sibling's empty frame
    can execute ordinary instructions while the transaction is pending. -/
def rules : Language.Rules Ty Op Unit where
  prim := primRule
  split _ t := some (t, .empty)
  join _ l r := if r = .empty then some l else none
  fits a b := decide (a = b)

end Vive.ProtocolLibrary
