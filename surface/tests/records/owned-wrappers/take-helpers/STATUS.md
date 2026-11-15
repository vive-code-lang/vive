# Private consuming wrapper inputs

Implemented and qualified under S-RECORD-013 at `ea8771b75`. The three original
packet files remain frozen at `78fa5c3b8`; their unsupported/unrun wording is the
pre-implementation record. [Qualification](QUALIFIED.json) gives current scope.

The normal CLI, both emitters, Core, Reference and native pointer/value roots
pass six client cases: five entering the helper and one carried constructor
pre-entry guard. Ordinary Err0 is successful `[1,0]`; callee traps before and after
unpack settle distinct duties. Scalar extras may use monomorphic inference;
wrapper nominal and `take` remain explicit. Earlier local-wrapper cases replay
separately as compatibility evidence. Direct wrapper returns remain future work.
