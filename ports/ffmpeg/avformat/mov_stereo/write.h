/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_mov_stereo.h>
#if CONFIG_LIBVIVE_SPHERE_MUX
#include <vive_sphere_mux.h>
#else
static void mov_write_vexu_proj_tag(AVFormatContext *s, AVIOContext *pb, const AVSphericalMapping *m);
#endif

typedef struct FFMovStereoWrite {
    AVFormatContext *format; AVIOContext *io; const AVSphericalMapping *mapping; uint64_t tag;
} FFMovStereoWrite;

bool ff_vive_most_put32(uint64_t raw, uint64_t v) { avio_wb32((AVIOContext *)(uintptr_t)raw, v); return true; }
bool ff_vive_most_put8(uint64_t raw, uint64_t v)  { avio_w8((AVIOContext *)(uintptr_t)raw, v); return true; }
bool ff_vive_most_tell(uint64_t raw, uint64_t *p) { *p = avio_tell((AVIOContext *)(uintptr_t)raw); return true; }
bool ff_vive_most_close(uint64_t raw, uint64_t p, uint64_t *size)
{
    *size = update_size((AVIOContext *)(uintptr_t)raw, p);
    return true;
}
bool ff_vive_most_rescale(uint64_t n, uint64_t d, uint64_t scale, uint64_t *value)
{
    *value = av_rescale((int32_t)n, scale, (int32_t)d);
    return true;
}
bool ff_vive_most_write_log(uint64_t raw, uint64_t event, uint64_t value)
{
    AVFormatContext *s = ((FFMovStereoWrite *)(uintptr_t)raw)->format;
    switch (event) {
    case 0: av_log(s, AV_LOG_WARNING, "Unsupported stereo_3d flags %x. st3d not written.\n", (unsigned)value); break;
    case 1: av_log(s, AV_LOG_WARNING, "Unsupported stereo_3d type %s. st3d not written.\n", av_stereo3d_type_name(value)); break;
    case 2: av_log(s, AV_LOG_WARNING, "Unsupported stereo 3d metadata. eyes not written.\n"); break;
    }
    return true;
}
bool ff_vive_most_put_proj(uint64_t raw)
{
    FFMovStereoWrite *j = (void *)(uintptr_t)raw;
#if CONFIG_LIBVIVE_SPHERE_MUX
    return vive_mov_mux_vexu((uintptr_t)j->io, j->tag);
#else
    mov_write_vexu_proj_tag(j->format, j->io, j->mapping);
    return true;
#endif
}
static int most_vexu(AVFormatContext *s, AVIOContext *pb, const AVStereo3D *stereo,
                     const AVSphericalMapping *sphere, uint64_t tag)
{
    uint64_t size;
    FFMovStereoWrite job = { s, pb, sphere, tag };
    const AVStereo3D *m = stereo ? stereo : &(const AVStereo3D){ 0 };
    vive_mov_stereo_write_vexu((uintptr_t)&job, (uintptr_t)pb, !!sphere, !!stereo, (unsigned)m->type,
                               (unsigned)m->flags, (unsigned)m->view, (unsigned)m->primary_eye, m->baseline,
                               (uint32_t)m->horizontal_disparity_adjustment.num,
                               (uint32_t)m->horizontal_disparity_adjustment.den, &size);
    return size;
}
