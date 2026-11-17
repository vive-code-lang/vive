/* SPDX-License-Identifier: LGPL-2.1-or-later
 * MPEG-4 ALS decoder, copyright 2009 Thilo Borgmann. */
#include "als_decoder.h"
#include "als_bit_state.h"

typedef struct ALSFrameCall {
    ALSDecContext *ctx;
    AVFrame *frame;
    AVPacket *packet;
    ALSBlockData block;
    unsigned int divisions[32], joint[2];
    uint32_t bs_info;
} ALSFrameCall;

bool ff_vive_als_init_bits(uint64_t h, uint64_t *code)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *code = (int64_t)init_get_bits8(&j->ctx->gb, j->packet->data, j->packet->size);
    return true;
}

bool ff_vive_als_read_frame(uint64_t h, uint64_t count, uint64_t random, uint64_t *code, uint64_t *highest)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    ALSDecContext *c = j->ctx;
    ALSSpecificConfig *s = &c->sconf;
    uint8_t state[24] = {0};
    uint64_t joint;
    c->cur_frame_length = count;
    c->highest_decoded_channel = -1;
    j->block.prev_raw_samples = c->prev_raw_samples;
    vive_ff_load_bits(state, &c->gb);
    if (!vive_als_frame_header(j->packet->data, (size_t)j->packet->size + AV_INPUT_BUFFER_PADDING_SIZE,
                               state, sizeof(state), s->ra_flag, random, s->mc_coding,
                               s->joint_stereo, c->js_switch, &joint)) return false;
    vive_ff_store_bits(&c->gb, state);
    c->js_switch = joint;
    if (!vive_als_schedule(h, c->avctx->ch_layout.nb_channels, random, s->mc_coding, s->joint_stereo,
                           joint, s->block_switching, c->num_blocks, s->floating, (int64_t)AVERROR_INVALIDDATA,
                           code)) return false;
    *highest = (int64_t)c->highest_decoded_channel;
    return true;
}

bool ff_vive_als_partitions(uint64_t h, uint64_t *info, uint64_t *count)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    j->joint[0] = j->joint[1] = 0;
    get_block_sizes(j->ctx, j->divisions, &j->bs_info);
    *info = j->bs_info;
    *count = j->ctx->num_blocks;
    return true;
}

bool ff_vive_als_block_length(uint64_t h, uint64_t b, uint64_t *length)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *length = j->divisions[b];
    return true;
}

bool ff_vive_als_independent(uint64_t h, uint64_t ra, uint64_t c, uint64_t *status)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *status = (int64_t)decode_blocks_ind(j->ctx, ra, c, j->divisions, j->joint);
    return true;
}

bool ff_vive_als_paired(uint64_t h, uint64_t ra, uint64_t c, uint64_t *status)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *status = (int64_t)decode_blocks(j->ctx, ra, c, j->divisions, j->joint);
    return true;
}

bool ff_vive_als_channel_ready(uint64_t h, uint64_t c, uint64_t *valid)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *valid = j->ctx->chan_data[c] >= j->ctx->chan_data_buffer;
    return true;
}

bool ff_vive_als_reset_dependencies(uint64_t h)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    memset(j->ctx->reverted_channels, 0, j->ctx->avctx->ch_layout.nb_channels * sizeof(int));
    return true;
}

static ALSBlockData *als_channel_block(ALSFrameCall *j, unsigned channel, unsigned offset,
                                      unsigned length, unsigned random)
{
    ALSDecContext *ctx = j->ctx;
    ALSBlockData *bd = &j->block;
    bd->block_length = length;
    bd->ra_block = random;
    bd->const_block = &ctx->const_block[channel];
    bd->shift_lsbs = &ctx->shift_lsbs[channel];
    bd->opt_order = &ctx->opt_order[channel];
    bd->store_prev_samples = &ctx->store_prev_samples[channel];
    bd->use_ltp = &ctx->use_ltp[channel];
    bd->ltp_lag = &ctx->ltp_lag[channel];
    bd->ltp_gain = ctx->ltp_gain[channel];
    bd->lpc_cof = ctx->lpc_cof[channel];
    bd->quant_cof = ctx->quant_cof[channel];
    bd->raw_samples = ctx->raw_samples[channel] + offset;
    bd->raw_other = NULL;
    return bd;
}

bool ff_vive_als_read_channel_block(uint64_t h, uint64_t c, uint64_t offset, uint64_t len, uint64_t ra,
                                    uint64_t *code)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *code = (int64_t)read_block(j->ctx, als_channel_block(j,c,offset,len,ra));
    return true;
}
bool ff_vive_als_read_weights(uint64_t h, uint64_t c, uint64_t *code)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *code = (int64_t)read_channel_data(j->ctx, j->ctx->chan_data[c], c);
    return true;
}
bool ff_vive_als_undo_channel(uint64_t h, uint64_t c, uint64_t offset, uint64_t *code)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *code = (int64_t)revert_channel_correlation(j->ctx, &j->block, j->ctx->chan_data,
                                                j->ctx->reverted_channels, offset, c);
    return true;
}
bool ff_vive_als_decode_channel(uint64_t h, uint64_t c, uint64_t offset, uint64_t len, uint64_t ra,
                                uint64_t *code)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *code = (int64_t)decode_block(j->ctx, als_channel_block(j,c,offset,len,ra));
    return true;
}

bool ff_vive_als_save_history(uint64_t h, uint64_t c)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    const ALSSpecificConfig *s = &j->ctx->sconf;
    return vive_als_history((uint8_t *)(j->ctx->raw_samples[c] - s->max_order),
                            (s->frame_length + s->max_order) * sizeof(int32_t),
                            s->frame_length, s->max_order);
}

bool ff_vive_als_highest(uint64_t h, uint64_t channel)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    j->ctx->highest_decoded_channel = FFMAX(j->ctx->highest_decoded_channel, (int)channel);
    return true;
}
bool ff_vive_als_read_floats(uint64_t h, uint64_t ra, uint64_t *code)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *code = (int64_t)read_diff_float_data(j->ctx, ra);
    return true;
}
bool ff_vive_als_remaining(uint64_t h, uint64_t *bits)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *bits = (int64_t)get_bits_left(&j->ctx->gb);
    return true;
}
bool ff_vive_als_bit_count(uint64_t h, uint64_t *bits)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *bits = get_bits_count(&j->ctx->gb);
    return true;
}
bool ff_vive_als_acquire_frame(uint64_t h, uint64_t n, uint64_t *code)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    j->ctx->frame_id++;
    j->frame->nb_samples = n;
    *code = (int64_t)ff_get_buffer(j->ctx->avctx, j->frame, 0);
    return true;
}

bool ff_vive_als_write_output(uint64_t h, uint64_t *ok)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    ALSDecContext *c = j->ctx;
    ALSSpecificConfig *s = &c->sconf;
    size_t ch = c->avctx->ch_layout.nb_channels, stride = s->frame_length + s->max_order;
    size_t n = c->cur_frame_length, width = av_get_bytes_per_sample(c->avctx->sample_fmt);
    *ok = vive_als_output((uint8_t *)c->raw_samples[0], (ch * stride - s->max_order) * sizeof(int32_t),
                          (uint8_t *)s->chan_pos, s->chan_pos ? ch * sizeof(int) : 0,
                          j->frame->data[0], ch * n * width, n, ch, stride, c->cs_switch,
                          c->avctx->bits_per_raw_sample, HAVE_BIGENDIAN);
    return true;
}
bool ff_vive_als_update_crc(uint64_t h, const uint8_t *src, size_t n, uint64_t seed, uint64_t *out)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    *out = av_crc(j->ctx->crc_table, seed, src, n);
    return true;
}
bool ff_vive_als_check_output_crc(uint64_t h, uint64_t *matches)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    ALSDecContext *c = j->ctx;
    size_t n = (size_t)c->cur_frame_length * c->avctx->ch_layout.nb_channels;
    size_t bytes = n * av_get_bytes_per_sample(c->avctx->sample_fmt);
    uint64_t next;
    uint8_t scratch[4];
    if (!vive_als_crc_order(h, j->frame->data[0], bytes, c->crc_buffer, c->crc_buffer ? bytes : 0,
                            scratch, sizeof(scratch), n, c->avctx->bits_per_raw_sample, HAVE_BIGENDIAN,
                            c->sconf.msb_first, c->crc, &next))
        return false;
    c->crc = next;
    *matches = (c->crc == c->crc_org);
    return true;
}

bool ff_vive_als_frame_note(uint64_t h, uint64_t reason, uint64_t arg)
{
    ALSFrameCall *j = (void *)(uintptr_t)h;
    AVCodecContext *c = j->ctx->avctx;
    switch (reason) {
    case 0: av_log(c, AV_LOG_WARNING, "Reading frame data failed. Skipping RA unit.\n"); break;
    case 1: av_log(c, AV_LOG_WARNING, "No channel data decoded.\n"); break;
    case 2: av_log(c, AV_LOG_ERROR, "CRC error.\n"); break;
    case 3: av_log(c, AV_LOG_ERROR, "Invalid channel data.\n"); break;
    case 4: av_log(c, AV_LOG_WARNING, "Invalid block length %u in channel data!\n", (unsigned)arg); break;
    case 5: av_log(c, AV_LOG_ERROR, "Overread %d\n", (int)arg); break;
    }
    return true;
}

static int decode_frame(AVCodecContext *av, AVFrame *frame, int *got, AVPacket *packet)
{
    ALSDecContext *c = av->priv_data;
    ALSSpecificConfig *s = &c->sconf;
    ALSFrameCall j = { .ctx = c, .frame = frame, .packet = packet };
    uint64_t status, emitted;
    if (!vive_als_decode_frame((uintptr_t)&j, packet->size, c->frame_id, s->samples, s->frame_length,
                               s->ra_distance, s->crc_enabled && (av->err_recognition & (AV_EF_CRCCHECK | AV_EF_CAREFUL)),
                               !!(av->err_recognition & AV_EF_EXPLODE), (int64_t)AVERROR_INVALIDDATA, &status, &emitted))
        return AVERROR_INVALIDDATA;
    if (emitted) *got = 1;
    return (int)status;
}
