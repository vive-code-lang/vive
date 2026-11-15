# Direct private wrapper returns

Implemented and qualified under S-RECORD-014 at `5617725a0`.
[Qualification](QUALIFIED.json) records six return-composition cases through
normal CLI, both emitters, Core, Reference and native pointer/value roots.
The original three files remain frozen at `d34f3157c`; their unsupported/unrun
wording is the pre-implementation state. Provider/numeric reasoning is reused.

A named return transfers its exact duty into a vacant typed result; a fresh
caller binding receives it only on success. Return through rebuild/forward
preserves metadata; traps publish no result duty. Ordinary assignment remains
non-move/non-copy for wrappers. Wrapper factories, public results and owning
Result/sums remain future work. Previous take cases replay separately as reuse.
