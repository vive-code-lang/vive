/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_frame.h>

#if CONFIG_AAC_LATM_DECODER
static int checked_latm_frame(AVCodecContext *, AVFrame *, int *, AVPacket *);
#endif

typedef struct AACFrameReader {
    AACDecContext *ac;
    AVCodecContext *avctx;
    AVFrame *frame;
    int *got;
    AVPacket *packet;
    GetBitContext gb;
    int error;
    const uint8_t *extra;
    size_t extra_size;
    uint8_t layout[MAX_ELEM_ID * 4][3];
} AACFrameReader;

static AACFrameReader *frame_reader(uint64_t handle)
{
    return (AACFrameReader *)(uintptr_t)handle;
}

static ChannelElement *frame_channel(uint64_t handle)
{
    return (ChannelElement *)(uintptr_t)handle;
}

static bool frame_result(AACFrameReader *f, int result)
{
    if (result >= 0)
        return true;
    f->error = result;
    return false;
}

bool ff_aac_frame_read(uint64_t handle, uint64_t width, uint64_t *value)
{
    *value = get_bits(&frame_reader(handle)->gb, width);
    return true;
}

bool ff_aac_frame_sync(uint64_t handle, uint64_t *sync)
{
    *sync = show_bits(&frame_reader(handle)->gb, 12);
    return true;
}

bool ff_aac_frame_position(uint64_t handle, uint64_t *position)
{
    *position = get_bits_count(&frame_reader(handle)->gb);
    return true;
}

bool ff_aac_frame_left(uint64_t handle, uint64_t *left)
{
    *left = get_bits_left(&frame_reader(handle)->gb);
    return true;
}

bool ff_aac_frame_skip(uint64_t handle, uint64_t bits)
{
    skip_bits_long(&frame_reader(handle)->gb, (int)bits);
    return true;
}

bool ff_aac_frame_align(uint64_t handle)
{
    align_get_bits(&frame_reader(handle)->gb);
    return true;
}

bool ff_aac_frame_codec(uint64_t handle, uint64_t *aot, uint64_t *short_frame,
                        uint64_t *config, uint64_t *sampling)
{
    const MPEG4AudioConfig *m = &frame_reader(handle)->ac->oc[1].m4ac;
    *aot = m->object_type;
    *short_frame = m->frame_length_short;
    *config = m->chan_config;
    *sampling = m->sampling_index;
    return true;
}

bool ff_aac_frame_channels(uint64_t handle, uint64_t *channels)
{
    *channels = frame_reader(handle)->avctx->ch_layout.nb_channels;
    return true;
}

bool ff_aac_frame_begin(uint64_t handle, uint64_t clear)
{
    AACFrameReader *f = frame_reader(handle);
    f->ac->frame = f->frame;
    if (clear)
        *f->got = 0;
    return true;
}

bool ff_aac_frame_configure(uint64_t handle)
{
    AACFrameReader *f = frame_reader(handle);
    return frame_result(f, frame_configure_elements(f->avctx));
}

bool ff_aac_frame_profile(uint64_t handle, uint64_t aot)
{
    AACFrameReader *f = frame_reader(handle);
    f->avctx->profile = aot - 1;
    f->ac->tags_mapped = 0;
    return true;
}

bool ff_aac_frame_push(uint64_t handle, uint64_t *acquired)
{
    *acquired = push_output_configuration(frame_reader(handle)->ac);
    return true;
}

bool ff_aac_frame_restore(uint64_t handle)
{
    pop_output_configuration(frame_reader(handle)->ac);
    return true;
}

bool ff_aac_frame_report(uint64_t handle, uint64_t issue, uint64_t kind, uint64_t tag)
{
    AACFrameReader *f = frame_reader(handle);
    int k = kind, id = tag;
    switch (issue) {
    case 0:
        if (f->avctx->debug & FF_DEBUG_STARTCODE)
            av_log(f->avctx, AV_LOG_DEBUG, "Elem type:%x id:%x\n", k, id);
        break;
    case 1: case 9:
        av_log(f->avctx, issue == 1 ? AV_LOG_DEBUG : AV_LOG_ERROR,
               "channel element %d.%d duplicate\n", k, id);
        break;
    case 2:
        av_log(f->avctx, AV_LOG_ERROR, "channel element %d.%d is not allocated\n", k, id);
        break;
    case 3:
        av_log(f->avctx, AV_LOG_ERROR, "Not evaluating a further program_config_element as this construct is dubious at best.\n");
        break;
    case 4:
        av_log(f->avctx, AV_LOG_ERROR, "skip_data_stream_element: "overread_err);
        break;
    case 5:
        av_log(f->avctx, AV_LOG_ERROR, "TYPE_FIL: "overread_err);
        break;
    case 6:
        av_log(f->avctx, AV_LOG_ERROR, "no frame data found\n");
        break;
    case 7:
        av_log(f->avctx, AV_LOG_ERROR, overread_err);
        break;
    case 8:
        avpriv_request_sample(f->avctx, "Unknown ER channel configuration %d", k);
        break;
    case 10:
        av_log(f->avctx, AV_LOG_ERROR, "invalid sampling rate index %d\n", k);
        break;
    case 11:
        av_log(f->avctx, AV_LOG_ERROR, "Error decoding AAC frame header.\n");
        break;
    case 12:
        avpriv_report_missing_feature(f->avctx, "AAC USAC fixed-point decoding");
        f->error = AVERROR_PATCHWELCOME;
        break;
    case 13:
        av_log(f->avctx, AV_LOG_ERROR, "ADTS header detected, probably as result of configuration misparsing\n");
        break;
    }
    return true;
}

bool ff_aac_frame_channel(uint64_t handle, uint64_t kind, uint64_t id, uint64_t *element)
{
    ChannelElement *che = ff_aac_get_che(frame_reader(handle)->ac, kind, id);
    if (che)
        che->present = 1;
    *element = (uintptr_t)che;
    return true;
}

bool ff_aac_frame_single(uint64_t handle, uint64_t element)
{
    AACFrameReader *f = frame_reader(handle);
    return frame_result(f, ff_aac_decode_ics(f->ac, &frame_channel(element)->ch[0], &f->gb, 0, 0));
}

bool ff_aac_frame_pair(uint64_t handle, uint64_t element)
{
    AACFrameReader *f = frame_reader(handle);
    return frame_result(f, decode_cpe(f->ac, &f->gb, frame_channel(element)));
}

bool ff_aac_frame_coupling(uint64_t handle, uint64_t element)
{
    AACFrameReader *f = frame_reader(handle);
    return frame_result(f, f->ac->proc.decode_cce(f->ac, &f->gb, frame_channel(element)));
}

bool ff_aac_frame_extension(uint64_t handle, uint64_t bytes, uint64_t previous,
                            uint64_t kind, uint64_t *consumed)
{
    AACFrameReader *f = frame_reader(handle);
    int n = decode_extension_payload(f->ac, &f->gb, bytes, frame_channel(previous), kind);
    *consumed = n;
    return frame_result(f, n);
}

bool ff_aac_frame_program(uint64_t handle, uint64_t alignment, uint64_t *tags)
{
    AACFrameReader *f = frame_reader(handle);
    int result;
    memset(f->layout, 0, sizeof(f->layout));
    result = decode_pce(f->avctx, &f->ac->oc[1].m4ac, f->layout, &f->gb, alignment);
    *tags = result;
    return frame_result(f, result);
}

bool ff_aac_frame_apply_program(uint64_t handle, uint64_t tags)
{
    AACFrameReader *f = frame_reader(handle);
    int result = ff_aac_output_configure(f->ac, f->layout, tags, OC_TRIAL_PCE, 1);
    if (!result)
        f->ac->oc[1].m4ac.chan_config = 0;
    return frame_result(f, result);
}

bool ff_aac_frame_er_count(uint64_t config, uint64_t *count)
{
    *count = ff_tags_per_config[config];
    return true;
}

bool ff_aac_frame_er_element(uint64_t config, uint64_t index, uint64_t *kind, uint64_t *id)
{
    *kind = ff_aac_channel_layout_map[config - 1][index][0];
    *id = ff_aac_channel_layout_map[config - 1][index][1];
    return true;
}

bool ff_aac_frame_render(uint64_t handle, uint64_t samples)
{
    spectral_to_sample(frame_reader(handle)->ac, samples);
    return true;
}

bool ff_aac_frame_output_spec(uint64_t handle, uint64_t *sbr, uint64_t *extended,
                              uint64_t *rate, uint64_t *status)
{
    const OutputConfiguration *oc = &frame_reader(handle)->ac->oc[1];
    *sbr = oc->m4ac.sbr;
    *extended = oc->m4ac.ext_sample_rate;
    *rate = oc->m4ac.sample_rate;
    *status = oc->status;
    return true;
}

bool ff_aac_frame_lock_output(uint64_t handle, uint64_t rate, uint64_t samples)
{
    AACFrameReader *f = frame_reader(handle);
    f->avctx->sample_rate = rate;
    f->avctx->frame_size = samples;
    f->ac->oc[1].status = OC_LOCKED;
    return true;
}

bool ff_aac_frame_ready(uint64_t handle, uint64_t *ready)
{
    *ready = !!frame_reader(handle)->ac->frame->data[0];
    return true;
}

bool ff_aac_frame_publish(uint64_t handle, uint64_t samples)
{
    AACFrameReader *f = frame_reader(handle);
    AVFrame *out = f->ac->frame;
    out->nb_samples = samples;
    out->sample_rate = f->avctx->sample_rate;
    out->flags |= AV_FRAME_FLAG_KEY;
    *f->got = 1;
    return true;
}

bool ff_aac_frame_clear(uint64_t handle)
{
    AACFrameReader *f = frame_reader(handle);
    av_frame_unref(f->ac->frame);
    *f->got = 0;
    return true;
}

bool ff_aac_frame_dual(uint64_t handle, uint64_t *mode, uint64_t *stereo)
{
    AACDecContext *ac = frame_reader(handle)->ac;
    *mode = ac->dmono_mode;
    *stereo = !av_channel_layout_compare(&ac->oc[1].ch_layout, &(AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO);
    return true;
}

bool ff_aac_frame_copy_channel(uint64_t handle, uint64_t dst, uint64_t src)
{
    AVFrame *out = frame_reader(handle)->frame;
    out->data[dst] = out->data[src];
    return true;
}

bool ff_aac_frame_adts(uint64_t handle)
{
    AACFrameReader *f = frame_reader(handle);
    return frame_result(f, parse_adts_frame_header(f->ac, &f->gb));
}

bool ff_aac_frame_usac(uint64_t handle)
{
#if CONFIG_AAC_DECODER
    AACFrameReader *f = frame_reader(handle);
    return frame_result(f, ff_aac_usac_decode_frame(f->avctx, f->ac, &f->gb, f->got));
#else
    return true;
#endif
}

bool ff_aac_frame_extra(uint64_t handle)
{
    AACFrameReader *f = frame_reader(handle);
    OutputConfiguration *oc = &f->ac->oc[1];
    oc->status = OC_NONE;
    return frame_result(f, decode_audio_specific_config(f->ac, f->avctx, oc, f->extra, f->extra_size * 8LL, 1));
}

bool ff_aac_frame_mono(uint64_t handle, uint64_t mode)
{
    frame_reader(handle)->ac->dmono_mode = mode;
    return true;
}

bool ff_aac_frame_open(uint64_t handle)
{
    AACFrameReader *f = frame_reader(handle);
    return frame_result(f, init_get_bits8(&f->gb, f->packet->data, f->packet->size));
}

static int aac_decode_frame(AVCodecContext *avctx, AVFrame *out, int *got, AVPacket *packet)
{
    AACFrameReader f = { .ac = avctx->priv_data, .avctx = avctx, .frame = out,
                         .got = got, .packet = packet, .error = AVERROR_INVALIDDATA };
    size_t mono_size;
    const uint8_t *mono = av_packet_get_side_data(packet, AV_PKT_DATA_JP_DUALMONO, &mono_size);
    uint64_t used;
    f.extra = av_packet_get_side_data(packet, AV_PKT_DATA_NEW_EXTRADATA, &f.extra_size);
    return vive_aac_frame_packet((uintptr_t)&f, packet->data, packet->size, !!f.extra,
                                 mono && mono_size ? 1 + *mono : 0, f.ac->force_dmono_mode,
                                 f.ac->is_fixed, &used) ? (int)used : f.error;
}
