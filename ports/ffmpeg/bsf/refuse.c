/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "bsf_vive.h"

/* Each diagnostic link replaces just the requested exported procedure. */
#ifdef REFUSE_CHOMP
bool vive_bsf_chomp(const uint8_t *p, size_t n, uint64_t *used) { return false; }
#elif defined(REFUSE_PREFIX)
bool vive_bsf_prefix(const uint8_t *p, size_t n, uint64_t at, uint64_t size, const uint8_t *extra,
                     size_t cap, uint64_t start, uint64_t len, uint64_t all, uint64_t key, uint64_t *out)
{ return false; }
#elif defined(REFUSE_PREPEND)
bool vive_bsf_prepend(const uint8_t *extra, size_t len, const uint8_t *p, size_t n,
                      uint8_t *dst, size_t cap, uint64_t *written) { return false; }
#endif
