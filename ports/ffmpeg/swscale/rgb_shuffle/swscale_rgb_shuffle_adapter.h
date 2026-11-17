/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef SWSCALE_RGB_SHUFFLE_ADAPTER_H
#define SWSCALE_RGB_SHUFFLE_ADAPTER_H
#include <swscale_rgb_alias.h>

#define VIVE_RGB_DIRECT(input,output,reverse) \
    do { vive_rgb_apply(src,dst,src_size,input,output,reverse,0,256,(ViveRgbBinding){0}); return; } while (0)
#define VIVE_RGB_WIDE(input,output,reverse,swap) \
    do { vive_rgb_apply(src,dst,src_size,input,output,reverse,swap,256,(ViveRgbBinding){0}); return; } while (0)

#define VIVE_RGB_PACKED_ROWS(X) \
    X(rgb15to16,15,16,0) X(rgb15tobgr24,15,24,1) X(rgb15to32,15,32,0) \
    X(rgb16tobgr24,16,24,1) X(rgb16to32,16,32,0) X(rgb16to15,16,15,0) \
    X(rgb24tobgr16,24,16,1) X(rgb24tobgr15,24,15,1) X(rgb24tobgr32,24,32,1) \
    X(rgb32to16,32,16,0) X(rgb32to15,32,15,0) X(rgb32tobgr24,32,24,1) \
    X(rgb24to15,24,15,0) X(rgb24to16,24,16,0) X(rgb24tobgr24,24,24,1) \
    X(rgb32tobgr16,32,16,1) X(rgb32tobgr15,32,15,1)

#define VIVE_RGB_PERMUTATIONS(X) \
    X(0321,0,3,2,1) X(2103,2,1,0,3) X(1230,1,2,3,0) X(3012,3,0,1,2) \
    X(3210,3,2,1,0) X(3102,3,1,0,2) X(2013,2,0,1,3) X(2130,2,1,3,0) X(1203,1,2,0,3)

#define VIVE_WRAP_PACKED(name,input,output,reverse) \
    static ViveRgbBinding bind_##name; \
    static void vive_##name(const uint8_t *src, uint8_t *dst, int bytes) { \
        vive_rgb_apply(src,dst,bytes,input,output,reverse,0,256,bind_##name); \
    }
VIVE_RGB_PACKED_ROWS(VIVE_WRAP_PACKED)
#undef VIVE_WRAP_PACKED

#define VIVE_WRAP_SHUFFLE(name,a,b,c,d) \
    static ViveRgbBinding bind_shuffle_##name; \
    static void vive_shuffle_##name(const uint8_t *src, uint8_t *dst, int bytes) { \
        vive_rgb_apply(src,dst,bytes,32,32,0,0,a|b<<2|c<<4|d<<6,bind_shuffle_##name); \
    }
VIVE_RGB_PERMUTATIONS(VIVE_WRAP_SHUFFLE)
#undef VIVE_WRAP_SHUFFLE

static void vive_rgb_shuffle_init(void) {
    int flags = av_get_cpu_flags();
#define VIVE_INSTALL_PACKED(name,input,output,reverse) \
    bind_##name = vive_rgb_binding(input,output,reverse,256,flags); name = vive_##name;
    VIVE_RGB_PACKED_ROWS(VIVE_INSTALL_PACKED)
#undef VIVE_INSTALL_PACKED
#define VIVE_INSTALL_SHUFFLE(name,a,b,c,d) \
    bind_shuffle_##name = vive_rgb_binding(32,32,0,a|b<<2|c<<4|d<<6,flags); shuffle_bytes_##name = vive_shuffle_##name;
    VIVE_RGB_PERMUTATIONS(VIVE_INSTALL_SHUFFLE)
#undef VIVE_INSTALL_SHUFFLE
}
#undef VIVE_RGB_PACKED_ROWS
#undef VIVE_RGB_PERMUTATIONS
#endif
