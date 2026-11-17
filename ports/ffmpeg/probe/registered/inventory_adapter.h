/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_probe_library(uint64_t index, uint64_t *enabled, uint64_t *name, uint64_t *major, uint64_t *minor,
                           uint64_t *micro, uint64_t *runtime, uint64_t *ident)
{
    *enabled=*name=*major=*minor=*micro=*runtime=*ident=0;
#define FFPROBE_LIB(number, lower, upper) case number: if (CONFIG_##upper) {        \
        *enabled=1; *name=(uintptr_t)"lib" #lower; *major=LIB##upper##_VERSION_MAJOR; \
        *minor=LIB##upper##_VERSION_MINOR; *micro=LIB##upper##_VERSION_MICRO;         \
        *runtime=lower##_version(); *ident=(uintptr_t)LIB##upper##_IDENT; } break
    switch (index) {
    FFPROBE_LIB(0, avutil, AVUTIL);
    FFPROBE_LIB(1, avcodec, AVCODEC);
    FFPROBE_LIB(2, avformat, AVFORMAT);
    FFPROBE_LIB(3, avdevice, AVDEVICE);
    FFPROBE_LIB(4, avfilter, AVFILTER);
    FFPROBE_LIB(5, swscale, SWSCALE);
    FFPROBE_LIB(6, swresample, SWRESAMPLE);
    }
#undef FFPROBE_LIB
    return true;
}

bool ff_vive_probe_next_pixel(uint64_t previous, uint64_t *item, uint64_t *name, uint64_t *flags,
                              uint64_t *parts, uint64_t *w, uint64_t *h, uint64_t *bits)
{
    const AVPixFmtDescriptor *pixel=av_pix_fmt_desc_next((const AVPixFmtDescriptor *)(uintptr_t)previous);
    *item=(uintptr_t)pixel;
    if (pixel) {
        *name=(uintptr_t)pixel->name; *flags=pixel->flags; *parts=pixel->nb_components;
        *w=pixel->log2_chroma_w; *h=pixel->log2_chroma_h; *bits=av_get_bits_per_pixel(pixel);
    } else {
        *name=*flags=*parts=*w=*h=*bits=0;
    }
    return true;
}

bool ff_vive_probe_pixel_depth(uint64_t item, uint64_t index, uint64_t *depth)
{ *depth=((const AVPixFmtDescriptor *)(uintptr_t)item)->comp[index].depth; return true; }
