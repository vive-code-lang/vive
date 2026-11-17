# Native observer supplement

The profile-local [host.c](host.c) preserves the original writer host's four-input
ABI, raw output sentinel and complete NativeJSON actor report. It adds two
volatile output guard words, checked before publication; a mismatch exits 5.
The writer actor/provider and frozen expected JSON remain unchanged. This closes
the packet's requested canary check before its first native run. The inherited
host had no such canaries, so earlier writer evidence is not relabeled.

The runner builds native **executables**, invokes each case in a fresh process
and retires the completed outputs. The packet's prospective library labels are
historical planning terminology; actual executable counts are reported separately.
Neither output guards nor complete finite actor agreement prove general native
correctness, helper-entry timing or finalizer behavior beyond observed histories.
