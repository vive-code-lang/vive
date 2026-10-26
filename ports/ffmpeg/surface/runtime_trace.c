/* Only diagnostic FFmpeg links instrument compiler-generated functions. */
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>

const void *surface_leaf_row(void);
const void *surface_leaf_adam7(void);
static _Atomic uint64_t ordinary_calls, adam7_calls;

void __cyg_profile_func_enter(void *callee, void *caller)
{
    (void)caller;
    if (callee == surface_leaf_row())
        atomic_fetch_add_explicit(&ordinary_calls, 1, memory_order_relaxed);
    else if (callee == surface_leaf_adam7())
        atomic_fetch_add_explicit(&adam7_calls, 1, memory_order_relaxed);
}

void __cyg_profile_func_exit(void *callee, void *caller)
{
    (void)callee;
    (void)caller;
}

__attribute__((destructor)) static void totals(void)
{
    fprintf(stderr, "VIVE-SURFACE-COUNTS %llu %llu\n",
            (unsigned long long)atomic_load(&ordinary_calls),
            (unsigned long long)atomic_load(&adam7_calls));
}
