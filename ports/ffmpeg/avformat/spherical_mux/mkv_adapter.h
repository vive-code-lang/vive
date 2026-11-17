/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include <vive_sphere_mux.h>

typedef struct FFSphereMuxJob {
    void *logctx;
    EbmlWriter *writer;
    const AVCodecParameters *par;
    uint8_t *private;
} FFSphereMuxJob;

bool ff_vive_sphere_mux_private(uint64_t raw, uint64_t type, uint64_t size)
{
    FFSphereMuxJob *job = (void *)(uintptr_t)raw;
    ebml_writer_add_uint(job->writer, MATROSKA_ID_VIDEOPROJECTIONTYPE, type);
    ebml_writer_add_bin(job->writer, MATROSKA_ID_VIDEOPROJECTIONPRIVATE, job->private, size);
    return true;
}
bool ff_vive_sphere_mux_angle(uint64_t raw, uint64_t id, uint64_t bits)
{
    FFSphereMuxJob *job = (void *)(uintptr_t)raw;
    ebml_writer_add_float(job->writer, id, av_int2double(bits));
    return true;
}
bool ff_vive_sphere_mux_mkv_warn(uint64_t raw, uint64_t matrix)
{
    FFSphereMuxJob *job = (void *)(uintptr_t)raw;
    if (matrix)
        av_log(job->logctx, AV_LOG_INFO, "Ignoring display matrix indicating non-orthogonal transformation.\n");
    else
        av_log(job->logctx, AV_LOG_WARNING, "Unknown projection type\n");
    return true;
}
bool ff_vive_sphere_mux_matrix(uint64_t raw, uint64_t *present, uint64_t *a, uint64_t *b, uint64_t *px,
                              uint64_t *c, uint64_t *d, uint64_t *py)
{
    FFSphereMuxJob *job = (void *)(uintptr_t)raw;
    const AVPacketSideData *sd = av_packet_side_data_get(job->par->coded_side_data,
                                 job->par->nb_coded_side_data, AV_PKT_DATA_DISPLAYMATRIX);
    const int32_t *m = sd ? (const int32_t *)sd->data : (const int32_t [6]){ 0 };
    *present = !!sd;
    *a = (uint32_t)m[0]; *b = (uint32_t)m[1]; *px = (uint32_t)m[2];
    *c = (uint32_t)m[3]; *d = (uint32_t)m[4]; *py = (uint32_t)m[5];
    return true;
}
bool ff_vive_sphere_mux_atan(uint64_t y, uint64_t x, uint64_t *angle)
{
    *angle = av_double2int(atan2((int32_t)y, (int32_t)x));
    return true;
}

static void mkv_write_video_projection(void *logctx, EbmlWriter *wr, const AVCodecParameters *par, uint8_t private[])
{
    FFSphereMuxJob job = { logctx, wr, par, private };
    const AVPacketSideData *sd = av_packet_side_data_get(par->coded_side_data, par->nb_coded_side_data,
                                                         AV_PKT_DATA_SPHERICAL);
    const AVSphericalMapping *m = sd ? (const AVSphericalMapping *)sd->data : &(const AVSphericalMapping){ 0 };
    ebml_writer_open_master(wr, MATROSKA_ID_VIDEOPROJECTION);
    vive_mkv_mux_projection(private, 20, (uintptr_t)&job, !!sd, (unsigned)m->projection,
                            (uint32_t)m->yaw, (uint32_t)m->pitch, (uint32_t)m->roll,
                            m->bound_top, m->bound_bottom, m->bound_left, m->bound_right, m->padding);
    ebml_writer_close_or_discard_master(wr);
}
