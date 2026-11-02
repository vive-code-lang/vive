#include "values.h"
#include <string.h>
_Static_assert(_Generic(&ff_vive_jfif_fetch, bool (*)(uint64_t, uint64_t *, uint64_t *): 1, default: 0), "incompatible Vive provider ff_vive_jfif_fetch");
_Static_assert(_Generic(&ff_vive_jfif_shape, bool (*)(uint64_t, uint64_t *, uint64_t *, uint64_t *): 1, default: 0), "incompatible Vive provider ff_vive_jfif_shape");
_Static_assert(_Generic(&ff_vive_jfif_log, bool (*)(uint64_t, uint64_t): 1, default: 0), "incompatible Vive provider ff_vive_jfif_log");
_Static_assert(_Generic(&ff_vive_jfif_unref, bool (*)(uint64_t): 1, default: 0), "incompatible Vive provider ff_vive_jfif_unref");
_Static_assert(_Generic(&ff_vive_jfif_reserve, bool (*)(uint64_t, uint64_t, uint64_t *, uint64_t *): 1, default: 0), "incompatible Vive provider ff_vive_jfif_reserve");
_Static_assert(_Generic(&ff_vive_jfif_write, bool (*)(uint64_t, uint64_t): 1, default: 0), "incompatible Vive provider ff_vive_jfif_write");
_Static_assert(_Generic(&ff_vive_jfif_props, bool (*)(uint64_t, uint64_t *): 1, default: 0), "incompatible Vive provider ff_vive_jfif_props");
_Static_assert(_Generic(&ff_vive_jfif_free, bool (*)(uint64_t): 1, default: 0), "incompatible Vive provider ff_vive_jfif_free");


static inline bool vv_local_15_vive_jfif_shape_p_0(const vv_bytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);

static inline bool vv_local_15_vive_jfif_shape_p_0(const vv_bytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  goto L0;
L0: s4 = a0.len; goto L1;
L1: if (s4 < UINT64_C(12)) goto L17; goto L2;
L2: {
  const uint64_t offset = UINT64_C(0);
  if (a0.len < UINT64_C(2)) goto L21;
#ifdef VV_BIG_WORD
    uint16_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(16, in_element);
#else
    uint64_t value = ((uint64_t)(a0.data + offset)[0] << 8) | (uint64_t)(a0.data + offset)[1];
#endif
  s5 = value; goto L3;
}
L3: if (s5 == UINT64_C(65496)) goto L4; goto L15;
L4: {
  const uint64_t offset = UINT64_C(2);
  if (a0.len < UINT64_C(4)) goto L21;
#ifdef VV_BIG_WORD
    uint16_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(16, in_element);
#else
    uint64_t value = ((uint64_t)(a0.data + offset)[0] << 8) | (uint64_t)(a0.data + offset)[1];
#endif
  s5 = value; goto L5;
}
L5: if (s5 == UINT64_C(65504)) goto L6; goto L9;
L6: {
  const uint64_t offset = UINT64_C(4);
  if (a0.len < UINT64_C(6)) goto L21;
#ifdef VV_BIG_WORD
    uint16_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(16, in_element);
#else
    uint64_t value = ((uint64_t)(a0.data + offset)[0] << 8) | (uint64_t)(a0.data + offset)[1];
#endif
  s7 = value; goto L7;
}
L7: s6 = s7 + UINT64_C(4); goto L8;
L8: if (s4 < s6) goto L17; goto L10;
L9: s6 = UINT64_C(2); goto L10;
L10: (*a1) = s6; goto L11;
L11: s7 = s4 - s6; goto L12;
L12: (*a2) = s7 + UINT64_C(440); goto L13;
L13: (*a3) = UINT64_C(0); goto L14;
L14: return true;
L15: (*a3) = UINT64_C(2); goto L16;
L16: goto L18;
L17: (*a3) = UINT64_C(1); goto L18;
L18: (*a1) = UINT64_C(0); goto L19;
L19: (*a2) = UINT64_C(0); goto L20;
L20: return true;
L21: return false;
}

static inline bool vive_jfif_shape(const uint8_t *p0, size_t n0, uint64_t *result0, uint64_t *result1, uint64_t *result2) {
  if (!vv_byte_range_valid(result0, sizeof *result0)) return false;
  if (vv_byte_ranges_overlap(result0, sizeof *result0, result1, sizeof *result1)) return false;
  if (vv_byte_ranges_overlap(result0, sizeof *result0, result2, sizeof *result2)) return false;
  if (!vv_byte_range_valid(result1, sizeof *result1)) return false;
  if (vv_byte_ranges_overlap(result1, sizeof *result1, result2, sizeof *result2)) return false;
  if (!vv_byte_range_valid(result2, sizeof *result2)) return false;
  if (!vv_byte_range_valid(p0, n0) || vv_byte_ranges_overlap(p0, n0, result0, sizeof *result0) || vv_byte_ranges_overlap(p0, n0, result1, sizeof *result1) || vv_byte_ranges_overlap(p0, n0, result2, sizeof *result2)) return false;
  vv_bytes x0 = { p0, n0 };
  uint64_t x1;
  uint64_t x2;
  uint64_t x3;
  if (!vv_local_15_vive_jfif_shape_p_0(x0, &x1, &x2, &x3)) return false;
  *result0 = x1;
  *result1 = x2;
  *result2 = x3;
  return true;
}



static inline bool vv_local_15_vive_jfif_write_p_0(const vv_bytes a0, const vv_mutbytes a1, const vv_bytes a2, const vv_bytes a3, const vv_bytes a4, const vv_bytes a5, const vv_bytes a6, const vv_bytes a7, const vv_bytes a8, uint64_t *restrict a9);
static inline bool vv_local_15_vive_jfif_write_p_1(const vv_mutbytes a0, const vv_bytes a1, const vv_bytes a2, uint64_t *restrict a3);
static inline bool vv_local_15_vive_jfif_write_p_2(const vv_bytes a0, const vv_mutbytes a1, uint64_t *restrict a2);
static inline bool vv_local_15_vive_jfif_write_p_3(const vv_bytes a0, const vv_mutbytes a1, uint64_t *restrict a2);
static inline bool vv_local_15_vive_jfif_write_p_4(uint64_t *restrict a0);

static inline bool vv_local_15_vive_jfif_write_p_0(const vv_bytes a0, const vv_mutbytes a1, const vv_bytes a2, const vv_bytes a3, const vv_bytes a4, const vv_bytes a5, const vv_bytes a6, const vv_bytes a7, const vv_bytes a8, uint64_t *restrict a9) {
  uint64_t s10;
  uint64_t s11;
  uint64_t s12;
  uint64_t s13;
  uint64_t s14;
  uint64_t s15;
  uint64_t s16;
  goto L0;
L0: s13 = UINT64_C(0); goto L1;
L1: s14 = UINT64_C(1); goto L2;
L2: s15 = UINT64_C(16); goto L3;
L3: s16 = UINT64_C(17); goto L4;
L4: s10 = a0.len; goto L5;
L5: {
  const uint64_t offset = UINT64_C(0);
  const uint64_t value = UINT64_C(18435766412179950150);
  if (a1.len < UINT64_C(8)) goto L16;
#ifdef VV_BIG_WORD
    uint64_t out_element = VV_BIG_WORD(64, (uint64_t)value);
    (memcpy)(a1.data + offset, &out_element, sizeof out_element);
#else
    (a1.data + offset)[0] = (uint8_t)(value >> 56);
    (a1.data + offset)[1] = (uint8_t)(value >> 48);
    (a1.data + offset)[2] = (uint8_t)(value >> 40);
    (a1.data + offset)[3] = (uint8_t)(value >> 32);
    (a1.data + offset)[4] = (uint8_t)(value >> 24);
    (a1.data + offset)[5] = (uint8_t)(value >> 16);
    (a1.data + offset)[6] = (uint8_t)(value >> 8);
    (a1.data + offset)[7] = (uint8_t)value;
#endif
  goto L6;
}
L6: {
  const uint64_t offset = UINT64_C(8);
  const uint64_t value = UINT64_C(5279907617450229760);
  if (a1.len < UINT64_C(16)) goto L16;
#ifdef VV_BIG_WORD
    uint64_t out_element = VV_BIG_WORD(64, (uint64_t)value);
    (memcpy)(a1.data + offset, &out_element, sizeof out_element);
#else
    (a1.data + offset)[0] = (uint8_t)(value >> 56);
    (a1.data + offset)[1] = (uint8_t)(value >> 48);
    (a1.data + offset)[2] = (uint8_t)(value >> 40);
    (a1.data + offset)[3] = (uint8_t)(value >> 32);
    (a1.data + offset)[4] = (uint8_t)(value >> 24);
    (a1.data + offset)[5] = (uint8_t)(value >> 16);
    (a1.data + offset)[6] = (uint8_t)(value >> 8);
    (a1.data + offset)[7] = (uint8_t)value;
#endif
  goto L7;
}
L7: {
  const uint64_t offset = UINT64_C(16);
  const uint64_t value = UINT64_C(0);
  if (a1.len < UINT64_C(20) || value > UINT64_C(4294967295)) goto L16;
#ifdef VV_BIG_WORD
    uint32_t out_element = VV_BIG_WORD(32, (uint32_t)value);
    (memcpy)(a1.data + offset, &out_element, sizeof out_element);
#else
    (a1.data + offset)[0] = (uint8_t)(value >> 24);
    (a1.data + offset)[1] = (uint8_t)(value >> 16);
    (a1.data + offset)[2] = (uint8_t)(value >> 8);
    (a1.data + offset)[3] = (uint8_t)value;
#endif
  goto L8;
}
L8: {
  const uint64_t offset = UINT64_C(20);
  const uint64_t value = UINT64_C(4291035554);
  if (a1.len < UINT64_C(24) || value > UINT64_C(4294967295)) goto L16;
#ifdef VV_BIG_WORD
    uint32_t out_element = VV_BIG_WORD(32, (uint32_t)value);
    (memcpy)(a1.data + offset, &out_element, sizeof out_element);
#else
    (a1.data + offset)[0] = (uint8_t)(value >> 24);
    (a1.data + offset)[1] = (uint8_t)(value >> 16);
    (a1.data + offset)[2] = (uint8_t)(value >> 8);
    (a1.data + offset)[3] = (uint8_t)value;
#endif
  goto L9;
}
L9: if (UINT64_C(24) > a1.len || UINT64_C(29) > a1.len - UINT64_C(24)) goto L16; if (vv_local_15_vive_jfif_write_p_1((vv_mutbytes){ (UINT64_C(29) ? a1.data + (size_t)UINT64_C(24) : a1.data), (size_t)UINT64_C(29) }, a2, a4, &s13)) goto L10; goto L16;
L10: if (UINT64_C(53) > a1.len || UINT64_C(29) > a1.len - UINT64_C(53)) goto L16; if (vv_local_15_vive_jfif_write_p_1((vv_mutbytes){ (UINT64_C(29) ? a1.data + (size_t)UINT64_C(53) : a1.data), (size_t)UINT64_C(29) }, a3, a4, &s14)) goto L11; goto L16;
L11: if (UINT64_C(82) > a1.len || UINT64_C(179) > a1.len - UINT64_C(82)) goto L16; if (vv_local_15_vive_jfif_write_p_1((vv_mutbytes){ (UINT64_C(179) ? a1.data + (size_t)UINT64_C(82) : a1.data), (size_t)UINT64_C(179) }, a5, a6, &s15)) goto L12; goto L16;
L12: if (UINT64_C(261) > a1.len || UINT64_C(179) > a1.len - UINT64_C(261)) goto L16; if (vv_local_15_vive_jfif_write_p_1((vv_mutbytes){ (UINT64_C(179) ? a1.data + (size_t)UINT64_C(261) : a1.data), (size_t)UINT64_C(179) }, a7, a8, &s16)) goto L13; goto L16;
L13: s11 = s10 - (*a9); goto L14;
L14: if ((*a9) > a0.len || s11 > a0.len - (*a9) || UINT64_C(440) > a1.len || s11 > a1.len - UINT64_C(440)) goto L16; if (vv_local_15_vive_jfif_write_p_2((vv_bytes){ (s11 ? a0.data + (size_t)(*a9) : a0.data), (size_t)s11 }, (vv_mutbytes){ (s11 ? a1.data + (size_t)UINT64_C(440) : a1.data), (size_t)s11 }, &s12)) goto L15; goto L16;
L15: return true;
L16: return false;
}

static inline bool vv_local_15_vive_jfif_write_p_1(const vv_mutbytes a0, const vv_bytes a1, const vv_bytes a2, uint64_t *restrict a3) {
  uint64_t s4;
  uint64_t s5;
  goto L0;
L0: s5 = a2.len; goto L1;
L1: if (!(UINT64_C(0) < a0.len && (*a3) <= UINT8_MAX)) goto L6; a0.data[UINT64_C(0)] = (uint8_t)(*a3); goto L2;
L2: if (UINT64_C(1) > a0.len || UINT64_C(16) > a0.len - UINT64_C(1)) goto L6; if (vv_local_15_vive_jfif_write_p_2(a1, (vv_mutbytes){ (UINT64_C(16) ? a0.data + (size_t)UINT64_C(1) : a0.data), (size_t)UINT64_C(16) }, &s4)) goto L3; goto L6;
L3:  goto L4;
L4: if (UINT64_C(17) > a0.len || s5 > a0.len - UINT64_C(17)) goto L6; if (vv_local_15_vive_jfif_write_p_2(a2, (vv_mutbytes){ (s5 ? a0.data + (size_t)UINT64_C(17) : a0.data), (size_t)s5 }, &s4)) goto L5; goto L6;
L5: return true;
L6: return false;
}

static inline bool vv_local_15_vive_jfif_write_p_2(const vv_bytes a0, const vv_mutbytes a1, uint64_t *restrict a2) {
  uint64_t s3;
  uint64_t s4;
  goto L0;
L0: s3 = a0.len; goto L1;
L1: if (s3 == UINT64_C(8)) goto L3; goto L2;
L2: if (s3 == UINT64_C(4)) goto L7; goto L11;
L3: {
  const uint64_t offset = UINT64_C(0);
  if (a0.len < UINT64_C(8)) goto L13;
#ifdef VV_LITTLE_WORD
    uint64_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(64, in_element);
#else
    uint64_t value = (uint64_t)(a0.data + offset)[0] | ((uint64_t)(a0.data + offset)[1] << 8) | ((uint64_t)(a0.data + offset)[2] << 16) | ((uint64_t)(a0.data + offset)[3] << 24) | ((uint64_t)(a0.data + offset)[4] << 32) | ((uint64_t)(a0.data + offset)[5] << 40) | ((uint64_t)(a0.data + offset)[6] << 48) | ((uint64_t)(a0.data + offset)[7] << 56);
#endif
  s4 = value; goto L4;
}
L4: {
  const uint64_t offset = UINT64_C(0);
  const uint64_t value = s4;
  if (a1.len < UINT64_C(8)) goto L13;
#ifdef VV_LITTLE_WORD
    uint64_t out_element = VV_LITTLE_WORD(64, (uint64_t)value);
    (memcpy)(a1.data + offset, &out_element, sizeof out_element);
#else
    (a1.data + offset)[0] = (uint8_t)value;
    (a1.data + offset)[1] = (uint8_t)(value >> 8);
    (a1.data + offset)[2] = (uint8_t)(value >> 16);
    (a1.data + offset)[3] = (uint8_t)(value >> 24);
    (a1.data + offset)[4] = (uint8_t)(value >> 32);
    (a1.data + offset)[5] = (uint8_t)(value >> 40);
    (a1.data + offset)[6] = (uint8_t)(value >> 48);
    (a1.data + offset)[7] = (uint8_t)(value >> 56);
#endif
  goto L5;
}
L5: (*a2) = UINT64_C(8); goto L6;
L6: return true;
L7: {
  const uint64_t offset = UINT64_C(0);
  if (a0.len < UINT64_C(4)) goto L13;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(a0.data + offset)[0] | ((uint64_t)(a0.data + offset)[1] << 8) | ((uint64_t)(a0.data + offset)[2] << 16) | ((uint64_t)(a0.data + offset)[3] << 24);
#endif
  s4 = value; goto L8;
}
L8: {
  const uint64_t offset = UINT64_C(0);
  const uint64_t value = s4;
  if (a1.len < UINT64_C(4) || value > UINT64_C(4294967295)) goto L13;
#ifdef VV_LITTLE_WORD
    uint32_t out_element = VV_LITTLE_WORD(32, (uint32_t)value);
    (memcpy)(a1.data + offset, &out_element, sizeof out_element);
#else
    (a1.data + offset)[0] = (uint8_t)value;
    (a1.data + offset)[1] = (uint8_t)(value >> 8);
    (a1.data + offset)[2] = (uint8_t)(value >> 16);
    (a1.data + offset)[3] = (uint8_t)(value >> 24);
#endif
  goto L9;
}
L9: (*a2) = UINT64_C(4); goto L10;
L10: return true;
L11: if (vv_local_15_vive_jfif_write_p_3(a0, a1, &(*a2))) goto L12; goto L13;
L12: return true;
L13: return false;
}

static inline bool vv_local_15_vive_jfif_write_p_3(const vv_bytes a0, const vv_mutbytes a1, uint64_t *restrict a2) {
  uint64_t s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  goto L0;
L0: s3 = a0.len; goto L1;
L1: { const uint64_t n = s3, d = UINT64_C(1); if (!(d != 0)) goto L17; s4 = n / d; s5 = n % d; goto L2; }
L2: if (s5 == UINT64_C(0)) goto L3; goto L17;
L3: s9 = a1.len; goto L4;
L4: { const uint64_t n = s9, d = UINT64_C(1); if (!(d != 0)) goto L17; s9 = n / d; s5 = n % d; goto L5; }
L5: if (s4 <= s9) goto L6; goto L17;
L6: s6 = UINT64_C(0); goto L7;
L7: s7 = UINT64_C(0); goto L8;
L8: if (s6 == 0 && s7 == 0 && s3 == a0.len && s3 <= a1.len && !vv_byte_ranges_overlap(a0.data, a0.len, a1.data, a1.len)) { vv_copy_disjoint(a1.data, a0.data, s3); s6 = s3; s7 = s3; goto L15; } if (s6 < s3) goto L9; goto L15;
L9: s8 = a0.data[s6]; goto L10;
L10: s6 = s6 + UINT64_C(1); goto L11;
L11: if (vv_local_15_vive_jfif_write_p_4(&s8)) goto L12; goto L17;
L12: if (!(s7 < a1.len && s8 <= UINT8_MAX)) goto L17; a1.data[s7] = (uint8_t)s8; goto L13;
L13: s7 = s7 + UINT64_C(1); goto L14;
L14: goto L8;
L15: (*a2) = s7; goto L16;
L16: return true;
L17: return false;
}

static inline bool vv_local_15_vive_jfif_write_p_4(uint64_t *restrict a0) {
  goto L0;
L0: return true;
}

static inline bool vive_jfif_write(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, const uint8_t *p6, size_t n6, const uint8_t *p7, size_t n7, const uint8_t *p8, size_t n8, uint64_t x9) {
  if (!vv_byte_range_valid(p0, n0)) return false;
  if (vv_byte_ranges_overlap(p0, n0, p1, n1)) return false;
  if (!vv_byte_range_valid(p1, n1)) return false;
  if (vv_byte_ranges_overlap(p1, n1, p2, n2)) return false;
  if (vv_byte_ranges_overlap(p1, n1, p3, n3)) return false;
  if (vv_byte_ranges_overlap(p1, n1, p4, n4)) return false;
  if (vv_byte_ranges_overlap(p1, n1, p5, n5)) return false;
  if (vv_byte_ranges_overlap(p1, n1, p6, n6)) return false;
  if (vv_byte_ranges_overlap(p1, n1, p7, n7)) return false;
  if (vv_byte_ranges_overlap(p1, n1, p8, n8)) return false;
  if (!vv_byte_range_valid(p2, n2)) return false;
  if (!vv_byte_range_valid(p3, n3)) return false;
  if (!vv_byte_range_valid(p4, n4)) return false;
  if (!vv_byte_range_valid(p5, n5)) return false;
  if (!vv_byte_range_valid(p6, n6)) return false;
  if (!vv_byte_range_valid(p7, n7)) return false;
  if (!vv_byte_range_valid(p8, n8)) return false;
  vv_bytes x0 = { p0, n0 };
  vv_mutbytes x1 = { p1, n1 };
  vv_bytes x2 = { p2, n2 };
  vv_bytes x3 = { p3, n3 };
  vv_bytes x4 = { p4, n4 };
  vv_bytes x5 = { p5, n5 };
  vv_bytes x6 = { p6, n6 };
  vv_bytes x7 = { p7, n7 };
  vv_bytes x8 = { p8, n8 };
  if (!vv_local_15_vive_jfif_write_p_0(x0, x1, x2, x3, x4, x5, x6, x7, x8, &x9)) return false;

  return true;
}

typedef struct {
  uint64_t f0;
} vv_local_16_vive_jfif_filter_type_1;
typedef struct {
  uint64_t f0;
} vv_local_16_vive_jfif_filter_type_2;

static inline bool vv_local_16_vive_jfif_filter_p_0(uint64_t *restrict a0, uint64_t *restrict a1);
static inline bool vv_local_16_vive_jfif_filter_p_1(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_local_16_vive_jfif_filter_p_2(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_local_16_vive_jfif_filter_p_3(uint64_t *restrict a0, uint64_t *restrict a1);
static inline bool vv_local_16_vive_jfif_filter_p_4(uint64_t *restrict a0);
static inline bool vv_local_16_vive_jfif_filter_p_5(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_local_16_vive_jfif_filter_p_6(uint64_t *restrict a0, uint64_t *restrict a1);
static inline bool vv_local_16_vive_jfif_filter_p_7(uint64_t *restrict a0, uint64_t *restrict a1);
static inline bool vv_local_16_vive_jfif_filter_p_8(vv_local_16_vive_jfif_filter_type_2 *restrict a0);
static inline bool vv_local_16_vive_jfif_filter_p_9(vv_local_16_vive_jfif_filter_type_1 *restrict a0);
static inline bool vv_local_16_vive_jfif_filter_p_10(uint64_t *restrict a0);

static inline bool vv_local_16_vive_jfif_filter_p_0(uint64_t *restrict a0, uint64_t *restrict a1) {
  vv_local_16_vive_jfif_filter_type_1 s2;
  vv_local_16_vive_jfif_filter_type_2 s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  goto L0;
L0: if (vv_local_16_vive_jfif_filter_p_1(&(*a0), &s4, &(*a1))) goto L1; goto L17;
L1: s2.f0 = s4; goto L2;
L2: if (vv_local_16_vive_jfif_filter_p_2(&(*a0), &s5, &s6, &s7)) goto L3; goto L5;
L3: if (s7 == UINT64_C(0)) goto L7; goto L4;
L4: if (vv_local_16_vive_jfif_filter_p_3(&(*a0), &s7)) goto L5; goto L5;
L5: (*a1) = UINT64_C(0) - UINT64_C(1094995529); goto L6;
L6: if (vv_local_16_vive_jfif_filter_p_4(&(*a0))) goto L16; goto L16;
L7: if (vv_local_16_vive_jfif_filter_p_5(&(*a0), &s6, &s4, &(*a1))) goto L8; goto L16;
L8: s3.f0 = s4; goto L9;
L9: if (vv_local_16_vive_jfif_filter_p_6(&(*a0), &s5)) goto L10; goto L11;
L10: if (vv_local_16_vive_jfif_filter_p_7(&(*a0), &(*a1))) goto L13; goto L12;
L11: (*a1) = UINT64_C(0) - UINT64_C(1094995529); goto L12;
L12: if (vv_local_16_vive_jfif_filter_p_8(&s3)) goto L16; goto L16;
L13: s4 = s3.f0; goto L14;
L14:  goto L15;
L15: (*a1) = UINT64_C(0); goto L16;
L16: if (vv_local_16_vive_jfif_filter_p_9(&s2)) goto L17; goto L17;
L17: return true;
}

static inline bool vv_local_16_vive_jfif_filter_p_1(uint64_t *restrict vv_foreign_arg0, uint64_t *restrict vv_foreign_arg1, uint64_t *restrict vv_foreign_arg2) {
  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */
  uint64_t vv_foreign_out1;
  uint64_t vv_foreign_out2;
  bool vv_foreign_status = ff_vive_jfif_fetch(*vv_foreign_arg0, &vv_foreign_out1, &vv_foreign_out2);
  if (vv_foreign_status) {
    *vv_foreign_arg1 = vv_foreign_out1;
  } else {
    *vv_foreign_arg2 = vv_foreign_out2;
  }
  return vv_foreign_status;
}

static inline bool vv_local_16_vive_jfif_filter_p_2(uint64_t *restrict vv_foreign_arg0, uint64_t *restrict vv_foreign_arg1, uint64_t *restrict vv_foreign_arg2, uint64_t *restrict vv_foreign_arg3) {
  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */
  uint64_t vv_foreign_out1;
  uint64_t vv_foreign_out2;
  uint64_t vv_foreign_out3;
  bool vv_foreign_status = ff_vive_jfif_shape(*vv_foreign_arg0, &vv_foreign_out1, &vv_foreign_out2, &vv_foreign_out3);
  if (vv_foreign_status) {
    *vv_foreign_arg1 = vv_foreign_out1;
    *vv_foreign_arg2 = vv_foreign_out2;
    *vv_foreign_arg3 = vv_foreign_out3;
  } else {
  }
  return vv_foreign_status;
}

static inline bool vv_local_16_vive_jfif_filter_p_3(uint64_t *restrict vv_foreign_arg0, uint64_t *restrict vv_foreign_arg1) {
  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */
  bool vv_foreign_status = ff_vive_jfif_log(*vv_foreign_arg0, *vv_foreign_arg1);
  if (vv_foreign_status) {
  } else {
  }
  return vv_foreign_status;
}

static inline bool vv_local_16_vive_jfif_filter_p_4(uint64_t *restrict vv_foreign_arg0) {
  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */
  bool vv_foreign_status = ff_vive_jfif_unref(*vv_foreign_arg0);
  if (vv_foreign_status) {
  } else {
  }
  return vv_foreign_status;
}

static inline bool vv_local_16_vive_jfif_filter_p_5(uint64_t *restrict vv_foreign_arg0, uint64_t *restrict vv_foreign_arg1, uint64_t *restrict vv_foreign_arg2, uint64_t *restrict vv_foreign_arg3) {
  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */
  uint64_t vv_foreign_out2;
  uint64_t vv_foreign_out3;
  bool vv_foreign_status = ff_vive_jfif_reserve(*vv_foreign_arg0, *vv_foreign_arg1, &vv_foreign_out2, &vv_foreign_out3);
  if (vv_foreign_status) {
    *vv_foreign_arg2 = vv_foreign_out2;
  } else {
    *vv_foreign_arg3 = vv_foreign_out3;
  }
  return vv_foreign_status;
}

static inline bool vv_local_16_vive_jfif_filter_p_6(uint64_t *restrict vv_foreign_arg0, uint64_t *restrict vv_foreign_arg1) {
  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */
  bool vv_foreign_status = ff_vive_jfif_write(*vv_foreign_arg0, *vv_foreign_arg1);
  if (vv_foreign_status) {
  } else {
  }
  return vv_foreign_status;
}

static inline bool vv_local_16_vive_jfif_filter_p_7(uint64_t *restrict vv_foreign_arg0, uint64_t *restrict vv_foreign_arg1) {
  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */
  uint64_t vv_foreign_out1;
  bool vv_foreign_status = ff_vive_jfif_props(*vv_foreign_arg0, &vv_foreign_out1);
  if (vv_foreign_status) {
  } else {
    *vv_foreign_arg1 = vv_foreign_out1;
  }
  return vv_foreign_status;
}

static inline bool vv_local_16_vive_jfif_filter_p_8(vv_local_16_vive_jfif_filter_type_2 *restrict a0) {
  uint64_t s1;
  goto L0;
L0: s1 = (*a0).f0; goto L1;
L1: if (vv_local_16_vive_jfif_filter_p_4(&s1)) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_local_16_vive_jfif_filter_p_9(vv_local_16_vive_jfif_filter_type_1 *restrict a0) {
  uint64_t s1;
  goto L0;
L0: s1 = (*a0).f0; goto L1;
L1: if (vv_local_16_vive_jfif_filter_p_10(&s1)) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_local_16_vive_jfif_filter_p_10(uint64_t *restrict vv_foreign_arg0) {
  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */
  bool vv_foreign_status = ff_vive_jfif_free(*vv_foreign_arg0);
  if (vv_foreign_status) {
  } else {
  }
  return vv_foreign_status;
}

static inline bool vive_jfif_filter(uint64_t x0, uint64_t *result) {
  uint64_t x1;
  if (!vv_local_16_vive_jfif_filter_p_0(&x0, &x1)) return false;
  *result = x1;
  return true;
}
