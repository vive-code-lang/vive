/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* E4: one C source, four targets. Freestanding: no headers. */
typedef long long i64;
typedef struct { i64 a; } S8;
typedef struct { i64 a, b; } S16;
typedef struct { i64 a, b, c; } S24;
typedef struct { i64 w[8]; } S64;
i64 take8(S8 s) { return s.a; }
i64 take16(S16 s) { return s.a + s.b; }
i64 take24(S24 s) { return s.a + s.c; }
i64 take64(S64 s) { return s.w[0] + s.w[7]; }
i64 take64_cptr(const S64 *s) { return s->w[0] + s->w[7]; }
S16 make16(i64 x) { S16 r = {x, x + 1}; return r; }
S24 make24(i64 x) { S24 r = {x, x + 1, x + 2}; return r; }
/* Caller passes the same local twice by value to an opaque callee. */
extern i64 opaque64(S64 s);
i64 call_twice(i64 x) { S64 s; for (int i = 0; i < 8; i++) s.w[i] = x + i; return opaque64(s) + opaque64(s); }
