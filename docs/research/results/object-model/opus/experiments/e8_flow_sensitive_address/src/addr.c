/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* E8: does taking a scalar's address force memory traffic everywhere, or only after escape points? */
extern void observe(const long *p);                                  /* unknown: may capture */
extern void observe_ne(__attribute__((noescape)) const long *p);     /* declared non-capturing */
extern void tick(void);                                              /* unknown call in the loop */
/* A: address taken only after the loop */
long late_borrow(long n) { long acc = 0; for (long i = 0; i < n; i++) { acc += i * i; tick(); } observe(&acc); return acc; }
/* B: address escapes before the loop; every tick() may now read/write acc */
long early_escape(long n) { long acc = 0; observe(&acc); for (long i = 0; i < n; i++) { acc += i * i; tick(); } return acc; }
/* C: address lent before the loop to a declared non-capturing callee */
long early_noescape(long n) { long acc = 0; observe_ne(&acc); for (long i = 0; i < n; i++) { acc += i * i; tick(); } return acc; }
