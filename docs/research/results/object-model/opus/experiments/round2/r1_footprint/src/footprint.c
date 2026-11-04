/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Round 2 R1: shallow (transported) footprint vs storage reached through a handle field. Valid C, no UB. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef struct { uint64_t count; uint64_t *cell; uint64_t pad[6]; } Holder; /* 64 bytes on LP64 */
typedef void (*Callback)(void);
static Holder *g_holder; /* the caller's original object, reachable from the callbacks */
static void cb_none(void) {}
static void cb_shallow(void) { g_holder->count += 1; }  /* mutates bytes that a by-value call copies */
static void cb_deep(void) { *g_holder->cell += 1; }     /* mutates storage behind a copied pointer */
__attribute__((noinline)) void observe_byval(Holder h, Callback cb, uint64_t out[4]) {
  out[0] = h.count; out[1] = *h.cell; cb(); out[2] = h.count; out[3] = *h.cell;
}
__attribute__((noinline)) void observe_byref(const Holder *h, Callback cb, uint64_t out[4]) {
  out[0] = h->count; out[1] = *h->cell; cb(); out[2] = h->count; out[3] = *h->cell;
}
static void run(const char *name, Callback cb) {
  uint64_t a[4], b[4], cell;
  Holder h;
  memset(&h, 0, sizeof h); cell = 10; h.count = 1; h.cell = &cell; g_holder = &h;
  observe_byval(h, cb, a);
  memset(&h, 0, sizeof h); cell = 10; h.count = 1; h.cell = &cell; g_holder = &h;
  observe_byref(&h, cb, b);
  printf("%-7s byval %llu %llu %llu %llu | byref %llu %llu %llu %llu | %s\n", name,
         (unsigned long long)a[0], (unsigned long long)a[1], (unsigned long long)a[2], (unsigned long long)a[3],
         (unsigned long long)b[0], (unsigned long long)b[1], (unsigned long long)b[2], (unsigned long long)b[3],
         memcmp(a, b, sizeof a) == 0 ? "same" : "DIFFER");
}
int main(void) {
  _Static_assert(sizeof(Holder) == 64, "LP64 layout expected");
  run("none", cb_none);
  run("shallow", cb_shallow);
  run("deep", cb_deep);
  return 0;
}
