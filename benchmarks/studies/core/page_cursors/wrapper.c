#include "vive_core.h"
__attribute__((visibility("hidden"))) bool page_worker(const vv_bytes a0, const vv_mutbytes a1, const vv_mutbytes a2, uint64_t a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t a6, uint64_t a7);

bool vive_copy_page(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7) {
  if (!vv_byte_range_valid(p0, n0)) return false;
  if (vv_byte_ranges_overlap(p0, n0, p1, n1)) return false;
  if (vv_byte_ranges_overlap(p0, n0, p2, n2)) return false;
  if (!vv_byte_range_valid(p1, n1)) return false;
  if (vv_byte_ranges_overlap(p1, n1, p2, n2)) return false;
  if (!vv_byte_range_valid(p2, n2)) return false;
  vv_bytes x0 = { p0, n0 };
  vv_mutbytes x1 = { p1, n1 };
  vv_mutbytes x2 = { p2, n2 };
  if (!page_worker(x0, x1, x2, x3, &x4, &x5, x6, x7)) return false;

  return true;
}

