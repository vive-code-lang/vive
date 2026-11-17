/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <sphere_formats/fields.h>
#include <sphere_formats/xml_keys.h>

typedef struct SphereMOV {
    MOVContext *mov;
    MOVStreamContext *stream;
    AVIOContext *io;
} SphereMOV;

static SphereMOV ff_vive_mov_sphere(MOVContext *c, AVIOContext *pb)
{
    const unsigned n = c->fc->nb_streams;
    return (SphereMOV){ c, n ? c->fc->streams[n-1]->priv_data : NULL, pb };
}

bool ff_vive_sphere_mov_be(uint64_t job, uint64_t *v)   { *v = avio_rb32(((SphereMOV *)(uintptr_t)job)->io); return true; }
bool ff_vive_sphere_mov_le(uint64_t job, uint64_t *v)   { *v = avio_rl32(((SphereMOV *)(uintptr_t)job)->io); return true; }
bool ff_vive_sphere_mov_byte(uint64_t job, uint64_t *v) { *v = avio_r8(((SphereMOV *)(uintptr_t)job)->io); return true; }
bool ff_vive_sphere_mov_skip(uint64_t job, uint64_t n)  { avio_skip(((SphereMOV *)(uintptr_t)job)->io, n); return true; }

bool ff_vive_sphere_mov_log(uint64_t job, uint64_t event, uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    void *ctx = ((SphereMOV *)(uintptr_t)job)->mov->fc;
    switch (event) {
    case 0: av_log(ctx, AV_LOG_ERROR, "Empty spherical video box\n"); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "Missing spherical video header\n"); break;
    case 2: av_log(ctx, AV_LOG_WARNING, "Unknown spherical version %d\n", (int)a); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "Missing projection box\n"); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "Missing projection header box\n"); break;
    case 5: av_log(ctx, AV_LOG_WARNING, "Unsupported cubemap layout %d\n", (int)a); break;
    case 6: av_log(ctx, AV_LOG_ERROR, "Invalid bounding rectangle coordinates %"PRIu32",%"PRIu32",%"PRIu32",%"PRIu32"\n",
                   (uint32_t)a, (uint32_t)b, (uint32_t)c, (uint32_t)d); break;
    case 7: av_log(ctx, AV_LOG_ERROR, "Unknown projection type: %s\n", av_fourcc2str((uint32_t)a)); break;
    case 8: av_log(ctx, AV_LOG_ERROR, "Invalid size for proj box: %"PRIu64"\n", a); break;
    case 9: av_log(ctx, AV_LOG_ERROR, "Invalid size for prji box: %d\n", (int)a); break;
    case 10: av_log(ctx, AV_LOG_WARNING, "Box has more bytes (%d) than prji box required (16) \n", (int)a); break;
    case 11: av_log(ctx, AV_LOG_ERROR, "Invalid child box of proj box: %s\n", av_fourcc2str((uint32_t)a)); break;
    case 12: av_log(ctx, AV_LOG_ERROR, "prji version %u, flag %u are not supported\n",
                    (unsigned)a & 255, (unsigned)(a >> 8)); break;
    case 13: av_log(ctx, AV_LOG_ERROR, "Invalid projection type in prji box: %s\n", av_fourcc2str((uint32_t)a)); break;
    }
    return true;
}

bool ff_vive_sphere_mov_put(uint64_t handle, uint64_t projection, uint64_t yaw, uint64_t pitch, uint64_t roll,
                            uint64_t padding, uint64_t left, uint64_t top, uint64_t right, uint64_t bottom)
{
    MOVStreamContext *sc = ((SphereMOV *)(uintptr_t)handle)->stream;
    AVSphericalMapping *prior = sc->spherical;
    sc->spherical = av_spherical_alloc(&sc->spherical_size);
    av_free(prior);
    if (!sc->spherical) return false;
    ff_vive_sphere_fields(sc->spherical, projection, yaw, pitch, roll, padding, left, top, right, bottom);
    return true;
}

bool ff_vive_sphere_mov_stereo(uint64_t handle, uint64_t mode)
{
    MOVStreamContext *sc = ((SphereMOV *)(uintptr_t)handle)->stream;
    sc->stereo3d = av_stereo3d_alloc_size(&sc->stereo3d_size);
    if (!sc->stereo3d) return false;
    sc->stereo3d->type = mode;
    return true;
}

static int mov_read_sv3d(MOVContext *c, AVIOContext *pb, MOVAtom atom)
{
    SphereMOV call = ff_vive_mov_sphere(c, pb);
    uint64_t status;
    return vive_mov_spherical_sv3d((uintptr_t)&call, c->fc->nb_streams, atom.size,
                                   (int64_t)AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}

static int mov_read_vexu_proj(MOVContext *c, AVIOContext *pb, MOVAtom atom)
{
    SphereMOV call = ff_vive_mov_sphere(c, pb);
    uint64_t status;
    return vive_mov_spherical_vexu((uintptr_t)&call, c->fc->nb_streams, atom.size,
                                   (int64_t)AVERROR(ENOMEM), (int64_t)AVERROR_PATCHWELCOME, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}

static int mov_parse_uuid_spherical(MOVStreamContext *sc, AVIOContext *pb, size_t len)
{
    uint8_t *text = av_malloc(len + 1);
    if (!text) return AVERROR(ENOMEM);
    text[len] = 0;
    int ret = ffio_read_size(pb, text, len);
    if (ret >= 0) {
        SphereMOV call = { NULL, sc, pb };
        vive_mov_spherical_xml(text, strlen((const char *)text), sphere_xml_text, sizeof(sphere_xml_text),
                               sphere_xml_offsets, sizeof(sphere_xml_offsets), (uintptr_t)&call,
                               !!sc->spherical, !!sc->stereo3d);
    }
    av_free(text);
    return ret;
}
