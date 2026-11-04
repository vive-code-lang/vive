/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* E5: what does an optimizer infer about a pointer parameter? One function per lattice point. */
typedef unsigned long uptr;
extern int *g_ptr; extern uptr g_addr;
extern void unknown(const int *p);
extern void unknown_noescape(__attribute__((noescape)) const int *p);
extern void opaque(void);
int read_only(const int *p) { return *p; }
int compare_ptr(const int *a, const int *b) { return a == b; }
int is_null(const int *p) { return p == 0; }
uptr to_int(const int *p) { return (uptr)p; }
const int *ret_ptr(const int *p) { return p; }
void store_ptr(const int *p) { g_ptr = (int *)p; }
void store_addr(const int *p) { g_addr = (uptr)p; }
int read_call_read(const int *p, void (*cb)(void)) { int a = *p; cb(); return a + *p; }
void write_through(int *p) { *p = 1; }
void pass_to_unknown(const int *p) { unknown(p); }
void pass_to_noescape(const int *p) { unknown_noescape(p); }
static __attribute__((noinline)) int callee_local(const int *a, const int *b) { return *a + *b; }
int caller_local(int x, int y) { return callee_local(&x, &y); }
/* Caller side: does the callee's declared boundary let the caller keep x private after the call? */
int escape_then_opaque(void) { int x = 1; unknown(&x); opaque(); return x; }
int noescape_then_opaque(void) { int x = 1; unknown_noescape(&x); opaque(); return x; }
/* Discriminating version (added after the first pair proved non-distinguishing, see RESULTS.md):
   after the call the caller overwrites x; only an escaped address lets opaque() observe/modify x. */
int escape_store_opaque(void) { int x = 1; unknown(&x); x = 2; opaque(); return x; }
int noescape_store_opaque(void) { int x = 1; unknown_noescape(&x); x = 2; opaque(); return x; }
