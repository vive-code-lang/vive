/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <sphere_formats/fields.h>

typedef struct SphereMKV {
    AVStream *stream;
    const MatroskaTrackVideoProjection *projection;
    void *logctx;
} SphereMKV;

static double ff_vive_sphere_double(uint64_t raw)
{
    double v;
    memcpy(&v, &raw, sizeof(v));
    return v;
}

static uint64_t ff_vive_sphere_bits(double v)
{
    uint64_t raw;
    memcpy(&raw, &v, sizeof(raw));
    return raw;
}

bool ff_vive_sphere_mkv_native_angles(uint64_t job, uint64_t raw)
{
    const MatroskaTrackVideoProjection *p = ((const SphereMKV *)(uintptr_t)job)->projection;
    AVSphericalMapping *m = (AVSphericalMapping *)(uintptr_t)raw;
    m->yaw   = (int32_t)(p->yaw   * (1 << 16));
    m->pitch = (int32_t)(p->pitch * (1 << 16));
    m->roll  = (int32_t)(p->roll  * (1 << 16));
    return true;
}

bool ff_vive_sphere_mkv_log(uint64_t handle, uint64_t event, uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    SphereMKV *m = (SphereMKV *)(uintptr_t)handle;
    switch (event) {
    case 0: av_log(m->logctx, AV_LOG_WARNING, "Unknown spherical metadata\n"); break;
    case 1: av_log(m->logctx, AV_LOG_ERROR, "Invalid bounding rectangle coordinates %"PRIu32",%"PRIu32",%"PRIu32",%"PRIu32"\n",
                   (uint32_t)a, (uint32_t)b, (uint32_t)c, (uint32_t)d); break;
    case 2: av_log(m->logctx, AV_LOG_ERROR, "Unknown spherical metadata\n"); break;
    case 3: av_log(m->logctx, AV_LOG_ERROR, "Missing projection private properties\n"); break;
    case 4: av_log(m->logctx, AV_LOG_WARNING, "Unknown spherical cubemap layout %"PRIu32"\n", (uint32_t)a); break;
    case 5: av_log(m->logctx, AV_LOG_WARNING, "Unknown spherical metadata type %"PRIu64"\n", a); break;
    case 6: av_log(m->logctx, AV_LOG_WARNING, "Ignoring non-2D rectangular projection in stream %u "
                   "(yaw %f, pitch %f, roll %f)\n", m->stream->index, m->projection->yaw,
                   m->projection->pitch, m->projection->roll); break;
    }
    return true;
}

bool ff_vive_sphere_mkv_alloc(uint64_t *raw, uint64_t *bytes)
{
    size_t size;
    AVSphericalMapping *m = av_spherical_alloc(&size);
    if (!m) return false;
    *raw = (uintptr_t)m;
    *bytes = size;
    return true;
}

bool ff_vive_sphere_mkv_write(uint64_t raw, uint64_t projection, uint64_t yaw, uint64_t pitch, uint64_t roll,
                              uint64_t padding, uint64_t left, uint64_t top, uint64_t right, uint64_t bottom)
{
    ff_vive_sphere_fields((AVSphericalMapping *)(uintptr_t)raw, projection, yaw, pitch, roll,
                          padding, left, top, right, bottom);
    return true;
}

bool ff_vive_sphere_mkv_attach(uint64_t handle, uint64_t raw, uint64_t size)
{
    AVCodecParameters *p = ((SphereMKV *)(uintptr_t)handle)->stream->codecpar;
    return !!av_packet_side_data_add(&p->coded_side_data, &p->nb_coded_side_data, AV_PKT_DATA_SPHERICAL,
                                     (void *)(uintptr_t)raw, size, 0);
}

bool ff_vive_sphere_mkv_drop(uint64_t raw)
{
    av_free((void *)(uintptr_t)raw);
    return true;
}

bool ff_vive_sphere_mkv_matrix(uint64_t handle, uint64_t angle, uint64_t flip)
{
    AVCodecParameters *p = ((SphereMKV *)(uintptr_t)handle)->stream->codecpar;
    AVPacketSideData *sd = av_packet_side_data_new(&p->coded_side_data, &p->nb_coded_side_data,
                                                   AV_PKT_DATA_DISPLAYMATRIX, 9 * sizeof(int32_t), 0);
    if (!sd) return false;
    av_display_rotation_set((int32_t *)sd->data, ff_vive_sphere_double(angle));
    av_display_matrix_flip((int32_t *)sd->data, flip, 0);
    return true;
}

static int mkv_parse_video_projection(AVStream *st, const MatroskaTrack *track, void *logctx)
{
    const MatroskaTrackVideoProjection *p = &track->video.projection;
    SphereMKV call = { st, p, logctx };
    uint64_t status;
    return vive_mkv_spherical(p->private.data, p->private.size, (uintptr_t)&call, p->type,
                              ff_vive_sphere_bits(p->yaw), ff_vive_sphere_bits(p->pitch),
                              ff_vive_sphere_bits(p->roll), (int64_t)AVERROR(ENOMEM), &status)
           ? (int)status : AVERROR_INVALIDDATA;
}
