/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sws_startup.h>

static void sws_init_swscale(SwsInternal *);
typedef void (*ViveStartupHorizontal)(SwsInternal *, int16_t *, int, const uint8_t *,
                                      const int16_t *, const int32_t *, int);
typedef struct ViveStartupRange {
    void (*luma)(int16_t *, int, uint32_t, int64_t);
    void (*chroma)(int16_t *, int16_t *, int, uint32_t, int64_t);
} ViveStartupRange;

bool ff_vive_sws_start_describe(uint64_t state, uint64_t side, uint64_t *components,
                                uint64_t *palette, uint64_t *hardware, uint64_t *rgb, uint64_t *mono)
{
    const SwsInternal *c = (const void *)(uintptr_t)state;
    enum AVPixelFormat fmt = side ? c->opts.dst_format : c->opts.src_format;
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fmt);
    *components = d->nb_components; *palette = !!(d->flags & AV_PIX_FMT_FLAG_PAL);
    *hardware = !!(d->flags & AV_PIX_FMT_FLAG_HWACCEL); *rgb = !!(d->flags & AV_PIX_FMT_FLAG_RGB);
    *mono = fmt == AV_PIX_FMT_MONOBLACK || fmt == AV_PIX_FMT_MONOWHITE;
    return true;
}

bool ff_vive_sws_start_xyz(uint64_t state)
{
    ff_sws_init_xyzdsp((void *)(uintptr_t)state);
    return true;
}

bool ff_vive_sws_start_output(uint64_t state)
{
    SwsInternal *c = (void *)(uintptr_t)state;
    ff_sws_init_output_funcs(c, &c->yuv2plane1, &c->yuv2planeX, &c->yuv2nv12cX, &c->yuv2packed1,
                             &c->yuv2packed2, &c->yuv2packedX, &c->yuv2anyX);
    return true;
}

bool ff_vive_sws_start_input(uint64_t state)
{
    SwsInternal *c = (void *)(uintptr_t)state;
    ff_sws_init_input_funcs(c, &c->lumToYV12, &c->alpToYV12, &c->chrToYV12,
                            &c->readLumPlanar, &c->readAlpPlanar, &c->readChrPlanar);
    return true;
}

bool ff_vive_sws_start_set_horizontal(uint64_t state, uint64_t family)
{
    SwsInternal *c = (void *)(uintptr_t)state;
#if defined(CONFIG_LIBVIVE_SWSCALE) && CONFIG_LIBVIVE_SWSCALE
    ViveStartupHorizontal h = ff_vive_sws_horizontal_family(VIVE_HORIZONTAL_PORTABLE, family);
#else
    static const ViveStartupHorizontal table[] = {
        hScale8To15_c, hScale8To19_c, hScale16To15_c, hScale16To19_c,
    };
    ViveStartupHorizontal h = table[family];
#endif
    c->hyScale = c->hcScale = h;
    return true;
}

bool ff_vive_sws_start_fast_horizontal(uint64_t state)
{
    SwsInternal *c = (void *)(uintptr_t)state;
    c->hyscale_fast = ff_hyscale_fast_c; c->hcscale_fast = ff_hcscale_fast_c;
    return true;
}

bool ff_vive_sws_start_set_chroma(uint64_t state)
{
    ((SwsInternal *)(uintptr_t)state)->needs_hcscale = 1;
    return true;
}

bool ff_vive_sws_start_range_init(uint64_t state)
{
    ff_sws_init_range_convert((void *)(uintptr_t)state);
    return true;
}

bool ff_vive_sws_start_set_range(uint64_t state, uint64_t family)
{
    static const ViveStartupRange table[] = {
        {NULL, NULL}, {lumRangeToJpeg_c, chrRangeToJpeg_c}, {lumRangeFromJpeg_c, chrRangeFromJpeg_c},
        {lumRangeToJpeg16_c, chrRangeToJpeg16_c}, {lumRangeFromJpeg16_c, chrRangeFromJpeg16_c},
    };
    SwsInternal *c = (void *)(uintptr_t)state;
    c->lumConvertRange = table[family].luma; c->chrConvertRange = table[family].chroma;
    return true;
}

bool ff_vive_sws_start_coefficients(uint64_t state)
{
    init_range_convert_constants((void *)(uintptr_t)state);
    return true;
}

bool ff_vive_sws_start_cpu_range(uint64_t state)
{
    SwsInternal *c = (void *)(uintptr_t)state;
#if ARCH_AARCH64
    ff_sws_init_range_convert_aarch64(c);
#elif ARCH_LOONGARCH64
    ff_sws_init_range_convert_loongarch(c);
#elif ARCH_RISCV
    ff_sws_init_range_convert_riscv(c);
#elif ARCH_X86
    ff_sws_init_range_convert_x86(c);
#endif
    return true;
}

bool ff_vive_sws_start_base(uint64_t state)
{
    sws_init_swscale((void *)(uintptr_t)state);
    return true;
}

bool ff_vive_sws_start_cpu_scale(uint64_t state)
{
    SwsInternal *c = (void *)(uintptr_t)state;
#if ARCH_PPC
    ff_sws_init_swscale_ppc(c);
#elif ARCH_X86
    ff_sws_init_swscale_x86(c);
#elif ARCH_AARCH64
    ff_sws_init_swscale_aarch64(c);
#elif ARCH_ARM
    ff_sws_init_swscale_arm(c);
#elif ARCH_LOONGARCH64
    ff_sws_init_swscale_loongarch(c);
#elif ARCH_RISCV
    ff_sws_init_swscale_riscv(c);
#endif
    return true;
}
