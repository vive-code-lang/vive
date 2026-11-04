/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Round 2 R3: output-commit legality for forwarding a public result pointer. Valid C, no UB. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#define SENTINEL 57005ull
typedef bool (*Worker)(uint64_t, uint64_t, uint64_t *);
/* Writes the output only on the success path. */
__attribute__((noinline)) static bool w_late(uint64_t a, uint64_t b, uint64_t *out) {
  uint64_t s;
  if (__builtin_add_overflow(a, b, &s)) return false;
  *out = s;
  return true;
}
/* Writes a (wrapped) prefix, then refuses on overflow. Fine behind a staging wrapper; wrong if forwarded. */
__attribute__((noinline)) static bool w_early(uint64_t a, uint64_t b, uint64_t *out) {
  *out = a + b;
  return *out >= a;
}
__attribute__((noinline)) static bool export_staged(Worker w, uint64_t a, uint64_t b, uint64_t *result) {
  uint64_t tmp;
  if (!w(a, b, &tmp)) return false;
  *result = tmp;
  return true;
}
__attribute__((noinline)) static bool export_forwarded(Worker w, uint64_t a, uint64_t b, uint64_t *result) {
  return w(a, b, result);
}
typedef struct { bool ok; uint64_t value; } Carried;
__attribute__((noinline)) Carried add_carried(uint64_t a, uint64_t b) {
  Carried r = { false, 0 };
  uint64_t s;
  if (!__builtin_add_overflow(a, b, &s)) { r.ok = true; r.value = s; }
  return r;
}
__attribute__((noinline)) uint64_t add_wrapping(uint64_t a, uint64_t b) { return a + b; }
static void show(const char *w, const char *x, Worker wf, bool forwarded, const char *label, uint64_t a, uint64_t b) {
  uint64_t result = SENTINEL;
  bool ok = forwarded ? export_forwarded(wf, a, b, &result) : export_staged(wf, a, b, &result);
  printf("%-5s %-9s %s ok=%d result=%llu\n", w, x, label, ok ? 1 : 0, (unsigned long long)result);
}
int main(void) {
  const uint64_t M = UINT64_MAX;
  show("late", "staged", w_late, false, "1+2", 1, 2);
  show("late", "staged", w_late, false, "M+1", M, 1);
  show("late", "forwarded", w_late, true, "1+2", 1, 2);
  show("late", "forwarded", w_late, true, "M+1", M, 1);
  show("early", "staged", w_early, false, "1+2", 1, 2);
  show("early", "staged", w_early, false, "M+1", M, 1);
  show("early", "forwarded", w_early, true, "1+2", 1, 2);
  show("early", "forwarded", w_early, true, "M+1", M, 1);
  Carried c1 = add_carried(1, 2), c2 = add_carried(M, 1);
  printf("carried 1+2 ok=%d value=%llu\n", c1.ok ? 1 : 0, (unsigned long long)c1.value);
  printf("carried M+1 ok=%d value=%llu\n", c2.ok ? 1 : 0, (unsigned long long)c2.value);
  printf("wrapping M+1 = %llu\n", (unsigned long long)add_wrapping(M, 1));
  return 0;
}
