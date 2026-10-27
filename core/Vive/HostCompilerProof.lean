import Vive.HostLanguage.Schedules

/-! The source checker validates a resource context at every command. Compilation
    turns each such context into a procedure entry, and each successful command
    transfers control to the next entry. Both return edges unwind through the
    closing procedure at index zero. -/

namespace Vive.HostLanguage

theorem checked_source_schedules (p : Host.Program) (ok : Host.check p = true)
    (closed : Host.Resource → Bool) (turns : List (Language.Turn Event)) :
    ∃ s, Language.run (runtime closed) (Language.erase (compile p)) (.active 1 0 {}) () turns =
        some (s,()) ∧ PrefixCustody (currentData s) ∧
        ∀ b y, s.result? = some (b,y) → ClosedCustody y :=
  checked_host_schedules p (compile_checked p ok) closed turns

end Vive.HostLanguage
