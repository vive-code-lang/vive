# Isolated call and assignment contexts

Each client exposes one entry. The [65 cases](cases.json) exercise nine
expression contexts and assignments to a local, in a branch, in a loop
and to a `val` parameter. In the assignment clients, `saved := s.N(0)`
gives the local its type before `Value` returns into it.

These are separate from the original 55 cases. See the [replay guide](../README.md)
for commands, the original sources and the native output checks.
