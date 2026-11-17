/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "oracle.c"
#include VVENC_SOURCE

static void log_message(void *ctx, int level, const char *format, va_list ap)
{
    printf("av-log %d ", level);
    vprintf(format, ap);
}

static void reset(enum Failure failure)
{
    memset(&boundary, 0, sizeof(boundary));
    boundary.failure = failure;
    for (unsigned i = 0; i < sizeof(boundary.payload); i++)
        boundary.payload[i] = (uint8_t)(i * 41 + 3);
    memset(boundary.packet, 0xb5, sizeof(boundary.packet));
}

static void test_init(int test, enum Failure fault)
{
    static char stats_file[] = "direct-pass.log";
    VVenCContext s = { .preset = VVENC_FAST, .qp = 33, .intra_refresh_sec = 2,
                       .stats = stats_file };
    AVCodecContext av = { .priv_data = &s, .width = 96, .height = 72,
                          .framerate = { 30000, 1001 }, .time_base = { 1, 25 },
                          .bit_rate = 140000, .thread_count = 3,
                          .flags = AV_CODEC_FLAG_GLOBAL_HEADER | AV_CODEC_FLAG_PASS2 };
    int expected = 0;
    reset(fault);
    av_log_set_level(test % 2 ? AV_LOG_VERBOSE : AV_LOG_INFO);
    av.color_trc = test % 3 == 0 ? AVCOL_TRC_SMPTE2084 : AVCOL_TRC_ARIB_STD_B67;
    av.color_primaries = test % 2 ? AVCOL_PRI_BT2020 : AVCOL_PRI_UNSPECIFIED;
    av.colorspace = AVCOL_SPC_BT2020_NCL;
    if (test & 1) av.framerate.den = -1;
    if (test & 2) av.flags |= AV_CODEC_FLAG_PASS1;
    if (test & 4) av.gop_size = 1;
    if (test == 20) {
        av.flags |= AV_CODEC_FLAG_INTERLACED_DCT; expected = AVERROR(EINVAL);
    } else if (test == 21) {
        av.bit_rate = 0; expected = AVERROR(EINVAL);
    } else if (test == 22) {
        av_dict_set(&s.vvenc_opts, "probe-missing", "1", 0);
        av_dict_set(&s.vvenc_opts, "RcsTatsFile", "test", 0);
        av_dict_set(&s.vvenc_opts, "PASSES", "3", 0);
        expected = AVERROR(EINVAL);
    } else if (test == 23) {
        av.flags = 0; av.color_trc = AVCOL_TRC_UNSPECIFIED;
        av.colorspace = AVCOL_SPC_BT709;
    }
    switch (fault) {
    case CANNOT_CREATE: case NO_UNIT: case NO_PAYLOAD: case NO_EXTRADATA:
        expected = AVERROR(ENOMEM); break;
    case CANNOT_OPEN: case CANNOT_PASS: expected = AVERROR_EXTERNAL; break;
    case NO_HEADERS: expected = AVERROR(EINVAL); break;
    case EMPTY_HEADERS: expected = AVERROR_INVALIDDATA; break;
    default: break;
    }
    printf("init-case %d fault=%d\n", test, fault);
    int code = ff_libvvenc_encoder.init(&av);
    printf("init-result %d encoder=%d unit=%d extradata=%d/%d done=%d\n", code,
           !!s.encoder, !!s.au, !!av.extradata, av.extradata_size, s.encode_done);
    av_assert0(code == expected);
    if (av.extradata) {
        av_assert0(av.extradata_size == 11);
        av_assert0(!memcmp(av.extradata, boundary.payload, av.extradata_size));
        for (int i = 0; i < AV_INPUT_BUFFER_PADDING_SIZE; i++)
            av_assert0(!av.extradata[av.extradata_size + i]);
    }
    av_assert0(ff_libvvenc_encoder.close(&av) == 0);
    av_dict_free(&s.vvenc_opts);
    av_free(av.extradata);
}

static void test_frame(unsigned id, enum Failure fault, int supplied, int initial_done,
                       int n, unsigned flags)
{
    static const int64_t timestamps[] = { AV_NOPTS_VALUE, -INT64_C(90071820930231),
                                           0, INT64_C(4611686018427387808) };
    uint16_t storage[3][256] = {{0}};
    AVFrame frame = { .width = 13 + (id & 3), .height = 5 + ((id >> 2) & 3),
                      .pts = timestamps[id % 4] };
    VVenCContext s = { .encoder = handle(), .au = &boundary.unit, .encode_done = initial_done };
    AVCodecContext av = { .priv_data = &s };
    AVPacket pkt = { .pts = -49, .dts = -51, .flags = AV_PKT_FLAG_CORRUPT, .size = -9 };
    int got = -7;
    reset(fault);
    boundary.expected_frame = supplied ? &frame : NULL;
    boundary.n = n; boundary.cts = timestamps[(id + 1) % 4];
    boundary.dts = timestamps[(id + 3) % 4];
    boundary.cts_valid = !!(flags & 1); boundary.dts_valid = !!(flags & 2);
    boundary.key = !!(flags & 4); boundary.done = !!(id & 1);
    boundary.unit.payload = boundary.payload;
    for (int i = 0; i < 3; i++) {
        int sign = (id >> i) & 1 ? -1 : 1;
        frame.linesize[i] = sign * (int)(32 + 2*i + ((id >> 2) & 1));
        frame.data[i] = (uint8_t *)(storage[i] + (sign < 0 ? 180 : 1));
    }
    printf("frame-case %u fault=%d input=%d initial-done=%d bytes=%d flags=%u\n",
           id, fault, supplied, initial_done, n, flags);
    int ret = ff_libvvenc_encoder.cb.encode(&av, &pkt, boundary.expected_frame, &got);
    int allocate = !initial_done && fault != ENCODE_ERROR && n > 0;
    int emitted = allocate && fault != PACKET_ERROR;
    av_assert0(boundary.encode_calls == !initial_done && boundary.buffer_calls == allocate);
    av_assert0(ret == (!initial_done && fault == ENCODE_ERROR ? AVERROR_EXTERNAL :
                        allocate && fault == PACKET_ERROR ? AVERROR(ENOSPC) : 0));
    av_assert0(got == (emitted ? 1 : -7));
    for (size_t i = 0; i < sizeof(boundary.packet); i++) {
        uint8_t expected = emitted && i >= 8 && i < 8+n ? boundary.payload[i-8] : 0xb5;
        av_assert0(boundary.packet[i] == expected);
    }
    printf("frame-result ret=%d got=%d done=%d bytes=%d flags=%d pts=%" PRId64 " dts=%" PRId64 "\n",
           ret, got, s.encode_done, pkt.size, pkt.flags, pkt.pts, pkt.dts);
}

static void test_close(unsigned mask, int fail)
{
    reset(fail ? CLOSE_ERROR : SUCCESS);
    VVenCContext s = { .encoder = mask & 1 ? handle() : NULL, .au = mask & 2 ? &boundary.unit : NULL };
    AVCodecContext av = { .priv_data = &s };
    printf("close-case %u fail=%d\n", mask, fail);
    int ret = ff_libvvenc_encoder.close(&av);
    av_assert0(ret == (s.encoder && fail ? AVERROR_EXTERNAL : 0));
    printf("close-result %d\n", ret);
}

static void message(void *ctx, int level, const char *format, ...)
{
    va_list ap;
    va_start(ap, format);
    vvenc_log_callback(ctx, level, format, ap);
    va_end(ap);
}

int main(void)
{
    static const int sizes[] = { -7, 0, 1, 13, 47 };
    static const enum Failure frame_faults[] = { SUCCESS, ENCODE_ERROR, PACKET_ERROR };
    av_log_set_callback(log_message);
    for (int f = SUCCESS; f <= NO_EXTRADATA; f++) test_init(f, f);
    for (int t = 20; t <= 23; t++) test_init(t, SUCCESS);
    unsigned frames = 0;
    for (unsigned f = 0; f < FF_ARRAY_ELEMS(frame_faults); f++)
        for (int input = 0; input < 2; input++) for (int done = 0; done < 2; done++)
            for (unsigned n = 0; n < FF_ARRAY_ELEMS(sizes); n++) for (unsigned flags = 0; flags < 8; flags++)
                test_frame(frames++, frame_faults[f], input, done, sizes[n], flags);
    for (unsigned mask = 0; mask < 4; mask++)
        for (int fail = 0; fail < 2; fail++) test_close(mask, fail);
    unsigned logs = 0;
    for (int ctx = 0; ctx < 2; ctx++) for (int verbosity = 0; verbosity <= 4; verbosity += 2) {
        boundary.config.m_verbosity = (vvencMsgLevel)verbosity;
        for (int level = -1; level <= 5; level++) {
            printf("log-case %u\n", logs++);
            message(ctx ? handle() : NULL, level, "probe-message level=%d string=%s sign=%d\n",
                    level, "VVenC", -73);
        }
    }
    printf("cases init=%d frames=%u close=8 logs=%u\n", NO_EXTRADATA + 5, frames, logs);
    return 0;
}
