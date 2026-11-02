/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_ZIP_H
#define VIVE_ZIP_H
#include <stdint.h>
#include <string.h>

#if (defined(__clang__) || defined(__GNUC__)) && (defined(__x86_64__) || defined(__aarch64__)) && \
    defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__ || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
#define VV_ZIP_VECTOR 1
#if defined(__x86_64__) && defined(__ELF__)
#define VV_ZIP_AVX2 __attribute__((target("avx2")))
#endif
typedef uint8_t vv_v8 __attribute__((vector_size(16)));
typedef uint16_t vv_v16 __attribute__((vector_size(16)));
typedef uint32_t vv_v32 __attribute__((vector_size(16)));
#define vv_zip_select(mask, yes, no) (((mask) & (yes)) | (~(mask) & (no)))
static inline vv_v8 vv_zip_splat8(uint64_t n) { return (vv_v8){0} + (uint8_t)n; }
static inline vv_v16 vv_zip_splat16(uint64_t n) { return (vv_v16){0} + (uint16_t)n; }
static inline vv_v32 vv_zip_splat32(uint64_t n) { return (vv_v32){0} + (uint32_t)n; }

#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
#define VV_ZIP_SWAP(big) (!(big))
#else
#define VV_ZIP_SWAP(big) (big)
#endif
static inline vv_v16 vv_zip_order16(vv_v16 v, int big) {
    return VV_ZIP_SWAP(big) ? (v << 8) | (v >> 8) : v;
}
static inline vv_v32 vv_zip_order32(vv_v32 v, int big) {
    if (!VV_ZIP_SWAP(big)) return v;
    return (v << 24) | ((v & UINT32_C(0xff00)) << 8) |
           ((v >> 8) & UINT32_C(0xff00)) | (v >> 24);
}
static inline vv_v8 vv_zip_load8(const uint8_t *p, int big) {
    vv_v8 x; (void)big; memcpy(&x,p,sizeof x); return x;
}
static inline vv_v16 vv_zip_load16(const uint8_t *p, int big) {
    vv_v16 x; memcpy(&x,p,sizeof x); return vv_zip_order16(x,big);
}
static inline vv_v32 vv_zip_load32(const uint8_t *p, int big) {
    vv_v32 x; memcpy(&x,p,sizeof x); return vv_zip_order32(x,big);
}
static inline void vv_zip_store8(uint8_t *p, vv_v8 v, int big) {
    (void)big; memcpy(p,&v,sizeof v);
}
static inline void vv_zip_store16(uint8_t *p, vv_v16 v, int big) {
    v=vv_zip_order16(v,big); memcpy(p,&v,sizeof v);
}
static inline void vv_zip_store32(uint8_t *p, vv_v32 v, int big) {
    v=vv_zip_order32(v,big); memcpy(p,&v,sizeof v);
}

/* The load and store touch exactly as many storage elements as there are
   arithmetic lanes. A byte view may begin at any address. */
typedef uint8_t vv_zip_u8x8 __attribute__((vector_size(8)));
typedef uint8_t vv_zip_u8x4 __attribute__((vector_size(4)));
typedef uint16_t vv_zip_u16x4 __attribute__((vector_size(8)));
static inline vv_zip_u16x4 vv_zip_order16x4(vv_zip_u16x4 v, int big) {
    return VV_ZIP_SWAP(big) ? (v << 8) | (v >> 8) : v;
}
#define VV_ZIP_WIDEN(storage, bits, narrow, order)                            \
static inline vv_v##bits vv_zip_load##storage##as##bits(const uint8_t *p, int big) { \
    narrow v; (void)big; memcpy(&v,p,sizeof v);                                \
    return __builtin_convertvector(order,vv_v##bits);                         \
}                                                                             \
static inline void vv_zip_store##storage##as##bits(uint8_t *p, vv_v##bits x, int big) { \
    narrow v=__builtin_convertvector(x,narrow); (void)big;                     \
    narrow stored=order; memcpy(p,&stored,sizeof stored);                     \
}
VV_ZIP_WIDEN(8,16,vv_zip_u8x8,v)
VV_ZIP_WIDEN(8,32,vv_zip_u8x4,v)
VV_ZIP_WIDEN(16,32,vv_zip_u16x4,vv_zip_order16x4(v,big))
#undef VV_ZIP_WIDEN

#define VV_ZIP_FIT(bits)                                                       \
static inline int vv_zip_fit##bits(vv_v##bits v, uint64_t mask) {             \
    uint64_t halves[2]; v &= ~vv_zip_splat##bits(mask);                         \
    memcpy(halves,&v,sizeof halves);                                           \
    return (halves[0] | halves[1]) == 0;                                      \
}
VV_ZIP_FIT(16)
VV_ZIP_FIT(32)
#undef VV_ZIP_FIT
typedef float vv_f4 __attribute__((vector_size(16)));
static inline vv_f4 vv_zip_f32(vv_v32 bits) {
    vv_f4 f; memcpy(&f,&bits,sizeof f); return f;
}
static inline vv_v32 vv_zip_bits32(vv_f4 f) {
    vv_v32 bits; memcpy(&bits,&f,sizeof bits); return bits;
}
#endif
#endif

#if defined(VV_ZIP_VECTOR) && defined(VIVE_IEEE_H) && !defined(VIVE_ZIP_IEEE_H)
#define VIVE_ZIP_IEEE_H
static inline vv_v32 vv_zip_lt32(vv_f4 a, vv_f4 b) {
#if !defined(__clang__)
    /* GCC can remove an unused comparison. Preserve invalid independently of
       whether its result is live, as in the scalar signaling operation. */
    const vv_v32 u=vv_zip_bits32(a), v=vv_zip_bits32(b);
    const vv_v32 nan=((u & UINT32_C(0x7fffffff)) > UINT32_C(0x7f800000)) |
                     ((v & UINT32_C(0x7fffffff)) > UINT32_C(0x7f800000));
    if (nan[0] | nan[1] | nan[2] | nan[3]) feraiseexcept(FE_INVALID);
#endif
    return ((vv_v32)(a < b)) & 1;
}
#endif
