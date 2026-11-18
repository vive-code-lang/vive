/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_IEEE_HALF_H
#define VIVE_IEEE_HALF_H
/* Cast at the use site so Clang sees the same floating policy as the checked
 * operation. The word carries interchange bits; Core has no binary16 slot. */
#if defined(__FLT16_MANT_DIG__) && __FLT16_MANT_DIG__ == 11 && __FLT16_MAX_EXP__ == 16
#define VV_IEEE_HAS_BINARY16 1
_Static_assert(sizeof(_Float16) == 2, "Vive binary16 interchange");
typedef union { _Float16 value; uint16_t encoding; } vv_ieee_binary16;
#define vv_ieee_f16(bits) ((vv_ieee_binary16){.encoding = (uint16_t)(bits)}.value)
#define vv_ieee_bits16(number) ((vv_ieee_binary16){.value = (number)}.encoding)
#else
#define VV_IEEE_HAS_BINARY16 0
#endif
#endif
