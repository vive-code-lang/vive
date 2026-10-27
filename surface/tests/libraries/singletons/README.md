# Omitted singleton payloads

Before implementation, twelve literal cases freeze how the checked word-library
bridge handles a missing output word. If the selected Surface payload domain
has exactly one value, it can reconstruct that value. `Done = 5..5` proves that
this is singleton reconstruction, not a hardcoded zero or truthy-success rule.
`Zero = 0..0` still carries an ordinary error when Core refuses.

Four negative sources require missing nonsingleton payloads to reject. Bool has
two values and is not an implicit Unit. A present output remains guarded even
for a singleton contract; its value is never silently replaced by the constant.
Unknown or unused formals still reject. This introduces no new source type,
foreign authority, cleanup behavior, public ABI elision or measured size win.
