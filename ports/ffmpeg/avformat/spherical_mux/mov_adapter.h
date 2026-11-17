/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sphere_mux.h>

bool ff_vive_sphere_mux_tell(uint64_t raw, uint64_t *pos)
{
    *pos = avio_tell((AVIOContext *)(uintptr_t)raw);
    return true;
}
bool ff_vive_sphere_mux_u32(uint64_t raw, uint64_t value)
{
    avio_wb32((AVIOContext *)(uintptr_t)raw, value);
    return true;
}
bool ff_vive_sphere_mux_end(uint64_t raw, uint64_t pos, uint64_t *size)
{
    *size = update_size((AVIOContext *)(uintptr_t)raw, pos);
    return true;
}
bool ff_vive_sphere_mux_source(uint64_t raw, uint64_t bitexact)
{
    avio_put_str((AVIOContext *)(uintptr_t)raw, bitexact ? "Lavf" : LIBAVFORMAT_IDENT);
    return true;
}
bool ff_vive_sphere_mux_warn(uint64_t raw, uint64_t projection)
{
    av_log((void *)(uintptr_t)raw, AV_LOG_WARNING, "Unsupported projection %d. sv3d not written.\n", (int)projection);
    return true;
}

static int mov_write_sv3d_tag(AVFormatContext *s, AVIOContext *pb, AVSphericalMapping *m)
{
    uint64_t size;
    vive_mov_mux_sv3d((uintptr_t)pb, (uintptr_t)s, !!(s->flags & AVFMT_FLAG_BITEXACT), (unsigned)m->projection,
                      (uint32_t)m->yaw, (uint32_t)m->pitch, (uint32_t)m->roll,
                      m->bound_top, m->bound_bottom, m->bound_left, m->bound_right, m->padding, &size);
    return size;
}

static uint64_t mov_vive_projection_tag(enum AVSphericalProjection projection)
{
    uint64_t tag;
    vive_mov_mux_projection_tag((unsigned)projection, &tag);
    return tag;
}
