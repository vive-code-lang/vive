#ifndef VIVE_ALLOCATION_H
#define VIVE_ALLOCATION_H

/* Allocation refusal is observable even when the value is immediately dropped.
   Preserve the real allocator result without a call or hardware memory fence.
   An input operand keeps the allocator's pointer identity available to alias analysis. */
static inline void *vv_allocation_result(void *p) {
#if defined(__clang__) || defined(__GNUC__)
    __asm__ __volatile__("" : : "r"(p));
    return p;
#else
    void *volatile observed = p;
    return observed;
#endif
}

#endif
