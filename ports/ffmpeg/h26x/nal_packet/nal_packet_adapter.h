/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_nal_packet.h>

typedef struct FFViveNALJob {
    H2645Packet *pkt;
    void *logctx;
    enum AVCodecID codec;
    int flags;
    const uint8_t *source;
} FFViveNALJob;

static FFViveNALJob *vive_nal_job(uint64_t handle)
{
    return (FFViveNALJob *)(uintptr_t)handle;
}

bool ff_vive_nalp_workspace(uint64_t handle, uint64_t size)
{
    FFViveNALJob *job = vive_nal_job(handle);
    H2645Packet *p = job->pkt;
    alloc_rbsp_buffer(&p->rbsp, size, !!(job->flags & H2645_FLAG_USE_REF));
    if (!p->rbsp.rbsp_buffer)
        return false;
    p->rbsp.rbsp_buffer_size = p->nb_nals = 0;
    return true;
}

bool ff_vive_nalp_start(uint64_t handle, uint64_t offset, uint64_t span, uint64_t *step)
{
    const uint8_t *src = vive_nal_job(handle)->source + offset;
    *step = find_next_start_code(src, src + span);
    return true;
}

bool ff_vive_nalp_make(uint64_t handle, uint64_t index, uint64_t positions)
{
    H2645Packet *p = vive_nal_job(handle)->pkt;
    H2645NAL *nals = av_fast_realloc(p->nals, &p->nal_buffer_size, (index + 1) * sizeof(*nals));
    if (!nals)
        return false;
    p->nals = nals;
    H2645NAL *nal = &nals[index];
    memset(nal, 0, sizeof(*nal));
    nal->skipped_bytes_pos_size = positions;
    nal->skipped_bytes_pos = av_malloc_array(positions, sizeof(*nal->skipped_bytes_pos));
    if (!nal->skipped_bytes_pos)
        return false;
    p->nals_allocated = index + 1;
    return true;
}

bool ff_vive_nalp_extract(uint64_t handle, uint64_t index, uint64_t offset,
                          uint64_t size, uint64_t *consumed)
{
    FFViveNALJob *job = vive_nal_job(handle);
    *consumed = ff_h2645_extract_rbsp(job->source + offset, size, &job->pkt->rbsp, &job->pkt->nals[index],
                                      !!(job->flags & H2645_FLAG_SMALL_PADDING));
    return true;
}

bool ff_vive_nalp_bits(uint64_t handle, uint64_t index, uint64_t minimum,
                       uint64_t trim, uint64_t *bytes, uint64_t *bits)
{
    H2645NAL *nal = &vive_nal_job(handle)->pkt->nals[index];
    nal->size_bits = get_bit_length(nal, minimum, trim);
    *bytes = nal->size;
    *bits = nal->size_bits;
    return true;
}

bool ff_vive_nalp_reader(uint64_t handle, uint64_t index, uint64_t *result)
{
    H2645NAL *nal = &vive_nal_job(handle)->pkt->nals[index];
    int ret = init_get_bits(&nal->gb, nal->data, nal->size_bits);
    if (ret >= 0)
        nal->type = 0;
    *result = ret;
    return true;
}

bool ff_vive_nalp_header(uint64_t handle, uint64_t index, uint64_t *outcome, uint64_t *layer)
{
    FFViveNALJob *job = vive_nal_job(handle);
    H2645NAL *nal = &job->pkt->nals[index];
    switch (job->codec) {
    case AV_CODEC_ID_VVC:   *outcome = vvc_parse_nal_header(nal, job->logctx); break;
    case AV_CODEC_ID_LCEVC: *outcome = lcevc_parse_nal_header(nal, job->logctx); break;
    case AV_CODEC_ID_HEVC:  *outcome = hevc_parse_nal_header(nal, job->logctx); break;
    default:                *outcome = h264_parse_nal_header(nal, job->logctx); break;
    }
    *layer = nal->nuh_layer_id;
    return true;
}

bool ff_vive_nalp_publish(uint64_t handle, uint64_t count)
{
    vive_nal_job(handle)->pkt->nb_nals = count;
    return true;
}

bool ff_vive_nalp_log(uint64_t handle, uint64_t event, uint64_t a, uint64_t b)
{
    FFViveNALJob *job = vive_nal_job(handle);
    switch (event) {
    case 0: av_log(job->logctx, AV_LOG_WARNING, "Exceeded next NALFF position, re-syncing.\n"); break;
    case 1: av_log(job->logctx, AV_LOG_DEBUG, "NALFF: Consumed only %d bytes instead of %d\n", (int)a, (int)b); break;
    case 2: av_log(job->logctx, AV_LOG_WARNING, "Failed to parse header of NALU (type %d): \"%s\". Skipping NALU.\n",
                   job->pkt->nals[a].type, av_err2str((int)b)); break;
    case 3: av_log(job->logctx, AV_LOG_ERROR, "No start code is found.\n"); break;
    case 4: av_log(job->logctx, AV_LOG_ERROR, "Invalid NAL unit size (%d > %d).\n", (int)a, (int)b); break;
    }
    return true;
}

bool ff_vive_nalp_drop_positions(uint64_t handle, uint64_t index)
{
    av_freep(&vive_nal_job(handle)->pkt->nals[index].skipped_bytes_pos);
    return true;
}

bool ff_vive_nalp_drop_records(uint64_t handle, uint64_t *buffer, uint64_t *shared)
{
    H2645Packet *p = vive_nal_job(handle)->pkt;
    av_freep(&p->nals);
    p->nals_allocated = p->nal_buffer_size = 0;
    *buffer = (uintptr_t)&p->rbsp;
    *shared = !!p->rbsp.rbsp_buffer_ref;
    return true;
}

bool ff_vive_nalp_clear_sizes(uint64_t buffer)
{
    H2645RBSP *rbsp = vive_rbsp(buffer);
    rbsp->rbsp_buffer_alloc_size = rbsp->rbsp_buffer_size = 0;
    return true;
}
