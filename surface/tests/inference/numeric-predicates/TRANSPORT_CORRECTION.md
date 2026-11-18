# Existing logical Bool transport

The original frozen packet's ProbeABI note was too broad. ProbeABI accepts word
carriers; Surface already lowers logical Bool to a guarded word. A separate
monomorphic package probe at source1d057dace/tools cdb6dd317 returns true as
ordinary result1 and false as ordinary result0, and builds the existing
uint64_t-result-pointer header (three commands exit0).

The main packet deliberately uses numeric Bit wrappers as a matched control.
Those wrappers are not required by the existing native ABI. No transport
restriction or new ABI follows from that design choice. The original forecast
and all26 frozen packet bytes are preserved. A separate direct logical Bool
wrapper reuses the original equality true/false/raw-refusal cases below; it adds
no independent histories. Record its actual source/reference/native outcome
separately before claiming that additional path.
