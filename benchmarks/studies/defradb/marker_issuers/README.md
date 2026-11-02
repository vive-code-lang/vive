# Core compilers for the captured DefraDB wires

The two historical source families use six compiler revisions. The source manifest restores each compiler's standard library, runtime, Lean modules and package files from a reachable public Git base, followed by the exact retained source changes. The comparison compiler and the held byte-search compiler share one patch. The two periodic-copy compilers share the independent-cursor patch. Staging and compilation use the benchmark suite's source patch and compiler locks.

A clean stage compared 2,407 source inputs byte for byte with the six historical Git objects. The application studies separately check emitted C and execute their public native callers. [Source manifest](sources.json) · [Per-compiler source comparison](qualification.json)
